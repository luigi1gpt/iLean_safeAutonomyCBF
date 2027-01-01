module

public import ILeanSafeAutonomyCBF.Synthesis.OCBF
public import ILeanSafeAutonomyCBF.Synthesis.HeldSafety
import ILeanSafeAutonomyCBF.CBF.HalfOpen

set_option linter.style.header false

/-! # Sampled OCBF execution in Section 8.2.2.3

Only the physical input is held. A successor problem can start with the
old input and a new slack. The hard reserve must cover motion of the state
and of the disturbance budget along the actual hold. Each piece has its
own one-sided derivatives, with no derivative across the join required.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.FreeOCP.Tracking

open SampledData ControlAffineSystem

/-- The duration restriction from a linear loss bound. A zero loss rate
allows any duration if the row is initially nonnegative. -/
theorem ocbf_hold_margin_iff {L r Δ : ℝ} (h : 0 ≤ L) :
    L * Δ ≤ r ↔ (L = 0 ∧ 0 ≤ r) ∨ (0 < L ∧ Δ ≤ r / L) := by
  rcases h.eq_or_lt with h | h
  · simp [← h]
  · simp [h, h.ne', le_div_iff₀ h, mul_comm Δ]

/-- On a half-open hold it suffices to estimate loss before the switch
and check the left limit of the row evaluated with the old input. -/
theorem ocbf_hold_of_Ico {a d L : ℝ} {r : ℝ → ℝ} (had : a < d)
    (hL : 0 ≤ L) (hm : L * (d - a) ≤ r a)
    (hl : ContinuousWithinAt r (Ico a d) d)
    (hd : ∀ t ∈ Ico a d, r a - L * (t - a) ≤ r t) : HasHoldMargin a d r := by
  refine ⟨L, hL, hm, fun t ht ↦ ?_⟩
  rcases ht.2.eq_or_lt with rfl | h
  · have hc : ContinuousWithinAt (fun s ↦ r s - (r a - L * (s - a))) (Ico a t) t :=
      hl.sub (continuousWithinAt_const.sub (continuousWithinAt_const.mul
        (continuousWithinAt_id.sub continuousWithinAt_const)))
    have he := nonneg_endpoint_of_Ico had hc fun s hs ↦ sub_nonneg.mpr (hd s hs)
    exact sub_nonneg.mp he
  · exact hd t ⟨ht.1, h⟩

variable {E U ι κ σ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {P : FreeOCP E U ι κ σ}
  {D : P.Tracking} {C : OCBFSpec E σ κ} {x : ℝ → E} {a d : ℝ} {y : U × ℝ}

/-- Signed robust reserve on the actual state trace, freezing just the input. -/
def ocbfReserve (P : FreeOCP E U ι κ σ) (C : OCBFSpec E σ κ)
    (x : ℝ → E) (u : U) (j : HardRow σ κ) (t : ℝ) : ℝ :=
  P.hardValue C.rows j t (x t) u - ‖P.hardGradient C.rows j t (x t)‖ * C.hardBudget t

/-- A feasible sample supplies the input limits. The extra margins supply
the three families of hard inequalities on the whole piece. -/
theorem ocbf_hard_on_hold (hf : (D.ocbf C a (x a)).Feasible y)
    (hm : ∀ j, HasHoldMargin a d (ocbfReserve P C x y.1 j)) :
    ∀ t ∈ Icc a d, y.1 ∈ P.hardInputs C.rows (C.hardBudget t) t (x t) := by
  have hu := hf.1
  rw [D.ocbf_hard] at hu
  exact fun _ ht ↦ ⟨hu.1, fun j ↦ sub_nonneg.mp ((hm j).nonneg ht)⟩

/-- Restart with the old physical input and the new optimal slack for that
input. No optimality of the old input at the successor is required. -/
theorem ocbf_restart (had : a ≤ d) (hf : (D.ocbf C a (x a)).Feasible y)
    (hm : ∀ j, HasHoldMargin a d (ocbfReserve P C x y.1 j)) :
    (D.ocbf C d (x d)).Feasible (y.1, (D.ocbf C d (x d)).bestSlack y.1) := by
  refine ⟨?_, le_max_right _ _⟩
  rw [D.ocbf_hard]
  exact ocbf_hard_on_hold hf hm d (right_mem_Icc.mpr had)

/-- Finite sampled execution with a conditional solver contract. No later
sample is assumed feasible. A solution on a closed piece uses the command
from its left endpoint, even when the next sample changes it. -/
structure OCBFRun (D : P.Tracking) (C : OCBFSpec E σ κ) (τ : Schedule)
    (N : ℕ) (p : Plan E U) (z : ℕ → U × ℝ) : Prop where
  first : τ.tick 0 = P.t₀
  last : τ.tick N = p.T
  horizon : p.T = D.plan.T
  start : p.x P.t₀ = P.initial
  applied : ∀ t ∈ Ico P.t₀ p.T, p.u t = τ.hold (fun n ↦ (z n).1) t
  piece : ∀ n < N, IsSolutionOn (fun q ↦ P.sys.closedLoop (fun _ ↦ (z n).1) q + D.w q.1)
    p.x (Icc (τ.tick n) (τ.tick (n + 1)))
  solve : ∀ n < N, (D.ocbf C (τ.tick n) (p.x (τ.tick n))).IsFeasible →
    (D.ocbf C (τ.tick n) (p.x (τ.tick n))).IsOptimal (z n)
  reserve : ∀ n < N, (D.ocbf C (τ.tick n) (p.x (τ.tick n))).IsOptimal (z n) →
    ∀ j, HasHoldMargin (τ.tick n) (τ.tick (n + 1)) (ocbfReserve P C p.x (z n).1 j)

namespace OCBFRun

variable {τ : Schedule} {N : ℕ} {p : Plan E U} {z : ℕ → U × ℝ}
  (h : D.OCBFRun C τ N p z) (h₀ : (D.ocbf C P.t₀ P.initial).IsFeasible)

include h h₀

/-- Propagate nonemptiness up to and including the final restart. -/
theorem recursive : ∀ n ≤ N, (D.ocbf C (τ.tick n) (p.x (τ.tick n))).IsFeasible := by
  intro n hn
  induction n with
  | zero => rwa [h.first, h.start]
  | succ n ih =>
    have ho := h.solve n hn (ih (Nat.le_of_succ_le hn))
    exact ⟨_, ocbf_restart (τ.strict n.lt_succ_self).le ho.1 (h.reserve n hn ho)⟩

/-- The optimal pair is selected at the sample. Only the input is applied
between samples, on the half-open interval of this command. -/
theorem active (n : ℕ) (hn : n < N) :
    (D.ocbf C (τ.tick n) (p.x (τ.tick n))).IsOptimal (z n) ∧
    ∀ t ∈ Ico (τ.tick n) (τ.tick (n + 1)), p.u t = (z n).1 ∧
      p.u t ∈ P.hardInputs C.rows (C.hardBudget t) t (p.x t) := by
  have ho := h.solve n hn (h.recursive h₀ n hn.le)
  refine ⟨ho, fun t ht ↦ ?_⟩
  have hi : t ∈ Ico P.t₀ p.T := by
    rw [← h.first, ← h.last]
    exact ⟨(τ.strict.monotone (Nat.zero_le n)).trans ht.1,
      ht.2.trans_le (τ.strict.monotone hn)⟩
  rw [h.applied t hi, τ.hold_eq _ ht]
  exact ⟨rfl, ocbf_hard_on_hold ho.1 (h.reserve n hn ho) t (Ico_subset_Icc_self ht)⟩

/-- Safety and both coordinate bounds at every time, including all joins
and the terminal state. The supplied solution can change derivative at
a switch. The lower projections and budget refer to the actual disturbance. -/
theorem safe (hc : P.HardChainOn C.rows p) (hl : P.LowerProjections C.rows p D.w)
    (hw : ∀ t ∈ Icc P.t₀ p.T, ‖D.w t‖ ≤ C.hardBudget t) :
    ∀ t ∈ Icc P.t₀ p.T, (∀ j, 0 ≤ P.b j (p.x t)) ∧ p.x t ∈ P.states.inputs := by
  intro t ht
  apply (P.hardBarrier_iff _).mp
  intro j
  have aux (n : ℕ) (hn : n ≤ N) : ∀ s ∈ Icc P.t₀ (τ.tick n),
      p.x s ∈ P.sys.hocbfRegion (P.hardBarrier j ∘ Prod.snd)
        (C.rows.α j) (C.rows.order j) s := by
    induction n with
    | zero =>
      rw [h.first, Icc_self]
      rintro s (rfl : s = P.t₀)
      rw [h.start]
      exact hc.initial j
    | succ n ih =>
      have hb : P.t₀ ≤ τ.tick n := h.first ▸ τ.strict.monotone (Nat.zero_le n)
      have hd : τ.tick (n + 1) ≤ p.T := h.last ▸ τ.strict.monotone hn
      have sub := Icc_subset_Icc hb hd
      have prev := ih (Nat.le_of_succ_le hn)
      have ho := h.solve n hn (h.recursive h₀ n (Nat.le_of_succ_le hn))
      have hu := ocbf_hard_on_hold ho.1 (h.reserve n hn ho)
      intro s hs
      rcases le_total s (τ.tick n) with he | he
      · exact prev s ⟨hs.1, he⟩
      exact hocbf_mem_on_disturbed_of_norm (M := C.hardBudget) (w := D.w)
        (k := fun _ ↦ (z n).1) (h.piece n hn) (prev _ (right_mem_Icc.mpr hb))
        (fun i hi q hq ↦ hc.regular j i hi q (sub hq))
        (fun i hi q hq ↦ hc.lower j i hi q (sub hq)) (hc.sign j)
        (fun i hi q hq ↦ hl j i hi q (sub hq))
        (fun q hq ↦ hw q (sub hq)) (fun q hq ↦ (hu q hq).2 j) s ⟨he, hs.2⟩
  exact mem_hocbfRegion_iff.mp (aux N le_rfl t (h.last.symm ▸ ht)) 0 (C.rows.order_pos j)

end OCBFRun

end SafeAutonomyCBF.FreeOCP.Tracking
