module

public import ILeanSafeAutonomyCBF.Synthesis.RelaxationGeometry
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-! # Recursive feasibility under a moving input box

The minimizer is sampled once. The physical and auxiliary commands are
held. The slack can be recomputed, including at the final node. Account
for the loss of both barrier rows and every moving box row separately.
-/

@[expose] public noncomputable section

open Set SafeAutonomyCBF.ControlAffineSystem

namespace SafeAutonomyCBF.RACBF

variable {E Z U ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

namespace Design

variable {D : Data E Z} (B : Design E Z U ι D)

/-- Actual segment under the two held controls. -/
def Hold (s d : ℝ) (x : E × Z) (w : U × ℝ) (y : ℝ → E × Z) : Prop :=
  y s = x ∧ IsSolutionOn ((joint B.plant B.aux).closedLoop (fun _ ↦ w)) y (Icc s d)

/-- Available margin in one hard row. -/
def margin (w : U × ℝ) (i : Option (Option (ι × Bool))) (t : ℝ) (y : E × Z) : ℝ :=
  (B.hardRows t y i).bound - (B.hardRows t y i).linear w

/-- One-sided loss bound and a sufficient initial margin on the same hold.
No loss bound is required for the freely relaxed row. -/
def Buffered (s d : ℝ) (w : U × ℝ) (y : ℝ → E × Z) : Prop :=
  ∀ i, ∃ L : ℝ, 0 ≤ L ∧ L * (d - s) ≤ B.margin w i s (y s) ∧
    ∀ t ∈ Icc s d, B.margin w i s (y s) - B.margin w i t (y t) ≤ L * (t - s)

variable {s d : ℝ} {x : E × Z} {w : U × ℝ} {y : ℝ → E × Z}

/-- The Lipschitz estimate may be conservative on improving rows. -/
theorem buffered_of_lipschitz (hsd : s ≤ d)
    (hl : ∀ i, ∃ L, LipschitzOnWith L (fun t ↦ B.margin w i t (y t)) (Icc s d) ∧
      (L : ℝ) * (d - s) ≤ B.margin w i s (y s)) :
    B.Buffered s d w y := by
  intro i
  obtain ⟨L, hL, hm⟩ := hl i
  refine ⟨L, L.coe_nonneg, hm, fun t ht ↦ ?_⟩
  have h := hL.dist_le_mul s (left_mem_Icc.mpr hsd) t ht
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm s, abs_of_nonneg (sub_nonneg.mpr ht.1)] at h
  exact (le_abs_self _).trans h

/-- Static input restrictions are inherited from the sampled decision. -/
theorem hard_on (hh : B.Buffered s d w y) (hw : w ∈ (B.point s (y s)).hard) :
    ∀ t ∈ Icc s d, w ∈ (B.point t (y t)).hard := by
  intro t ht
  rw [B.point_eq] at hw ⊢
  refine mem_jointInputs.mpr ⟨(mem_jointInputs.mp hw).1, fun i ↦ ?_⟩
  obtain ⟨L, hL, hm, hdrop⟩ := hh i
  apply sub_nonneg.mp
  change 0 ≤ B.margin w i t (y t)
  have hlim := mul_le_mul_of_nonneg_left (sub_le_sub_left ht.2 s) hL
  linarith only [hdrop t ht, hm, hlim]

/-- Carry the *same* command all the way to the endpoint. The terminal
program admits a fresh slack, and both high-order regions are maintained. -/
theorem held_successor (h : IsRACBFWith B.plant B.aux D 0) (hs : Signs D)
    (ht : 0 ≤ s) (hd : s ≤ d) (hx : x ∈ safe B.plant B.aux D s)
    (hw : w ∈ (B.point s x).hard) (hp : B.Hold s d x w y) (hb : B.Buffered s d w y) :
    (∀ t ∈ Icc s d, y t ∈ safe B.plant B.aux D t ∧ w ∈ (B.point t (y t)).hard) ∧
      (B.point d (y d)).IsFeasible := by
  have hall := B.hard_on hb (hp.1.symm ▸ hw)
  have hmain := h.main.mem_on ht hp.2 (hp.1.symm ▸ hx.1)
    (fun i hi _ _ ↦ hs.main i hi _) (fun t hst _ ↦ (hall t hst).1.2)
  have hz := solutionOn_augment_snd (S := B.plant) (A := B.aux) (Un := B.plant.inputs)
    (R := ContinuousLinearMap.id ℝ U) (J := 0) (hUn := B.plant.closed_inputs) hp.2
  have haux := h.aux.chain.mem_on ht hz (hp.1.symm ▸ hx.2)
    (fun i hi _ _ ↦ hs.aux i hi _) (fun t hst _ ↦ (hall t hst).1.1.2.2)
  exact ⟨fun t hst ↦ ⟨⟨hmain t hst, haux t hst⟩, hall t hst⟩,
    (B.point d (y d)).isFeasible_iff.mpr ⟨w, hall d (right_mem_Icc.mpr hd)⟩⟩

variable (τ : ℕ → ℝ)

/-- N transitions from node k. Every optimal decision must admit an
actual segment. Every resulting solution must satisfy all hard rows,
physical safety throughout the hold, and the remaining recursion. -/
def Recursive : ℕ → ℕ → E × Z → Prop
  | 0, k, x => (B.point (τ k) x).IsFeasible
  | N + 1, k, x => (B.point (τ k) x).HasOptimum ∧
    ∀ z, (B.point (τ k) x).IsOptimal z →
      (∃ y, B.Hold (τ k) (τ (k + 1)) x z.1 y) ∧
      ∀ y, B.Hold (τ k) (τ (k + 1)) x z.1 y →
        (∀ t ∈ Icc (τ k) (τ (k + 1)), 0 ≤ D.b (y t).1 ∧ z.1 ∈ (B.point t (y t)).hard) ∧
        Recursive N (k + 1) (y (τ (k + 1)))

/-- Only the first node needs an independent feasible witness. Each
subsequent witness is produced by the preceding hold. -/
theorem recursive_of_buffered (h : IsRACBFWith B.plant B.aux D 0) (hs : Signs D)
    (ht : 0 ≤ τ 0) (hm : StrictMono τ) (he : Continuous (fun u : U ↦ B.C ‖u‖)) {T : ℕ}
    (hc : ∀ j < T, IsCompact (B.plant.inputs ∩ (B.bounds.atTime (τ j)).inputs))
    (K : ℕ → Set (E × Z))
    (run : ∀ j < T, ∀ z ∈ K j, z ∈ safe B.plant B.aux D (τ j) → ∀ v,
      (B.point (τ j) z).IsOptimal v → ∃ p, B.Hold (τ j) (τ (j + 1)) z v.1 p)
    (loss : ∀ j < T, ∀ z ∈ K j, z ∈ safe B.plant B.aux D (τ j) → ∀ v,
      (B.point (τ j) z).IsOptimal v → ∀ p, B.Hold (τ j) (τ (j + 1)) z v.1 p →
        B.Buffered (τ j) (τ (j + 1)) v.1 p ∧ p (τ (j + 1)) ∈ K (j + 1))
    {N k : ℕ} (hn : k + N ≤ T) (hx : x ∈ safe B.plant B.aux D (τ k))
    (hkx : x ∈ K k) (hf : (B.point (τ k) x).IsFeasible) : B.Recursive τ N k x := by
  induction N generalizing k x with
  | zero => exact hf
  | succ N ih =>
    have hk : k < T := by omega
    have ht' := ht.trans (hm.monotone (Nat.zero_le k))
    have hd := (hm (Nat.lt_succ_self k)).le
    rw [Recursive]
    refine ⟨(B.optimum_iff _ _ h ht' (hc k hk) he).mpr hf, fun v hv ↦
      ⟨run k hk x hkx hx v hv, fun p hp ↦ ?_⟩⟩
    obtain ⟨hb, hk'⟩ := loss k hk x hkx hx v hv p hp
    obtain ⟨hall, he'⟩ := B.held_successor h hs ht' hd hx hv.1.1 hp hb
    exact ⟨fun t hat ↦ ⟨(safe_outputs h.degree.pos (hall t hat).1).2.2, (hall t hat).2⟩,
      ih (by omega : k + 1 + N ≤ T) (hall _ (right_mem_Icc.mpr hd)).1 hk' he'⟩

end Design

end SafeAutonomyCBF.RACBF
