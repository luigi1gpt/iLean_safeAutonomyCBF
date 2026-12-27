module

public import ILeanSafeAutonomyCBF.EventDriven.HighSafety
public import ILeanSafeAutonomyCBF.EventDriven.Reset
import Mathlib.Analysis.Calculus.Deriv.Comp

set_option linter.style.header false

@[expose] public noncomputable section

open Set SafeAutonomyCBF.ModelMatching

namespace SafeAutonomyCBF.EventDriven

variable {E U ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]


variable {D : Set E} {J K : Set ℝ} {a : ℝ} {F : E → U → E} {g : E → ℝ}
  {α : ℕ → ℝ → ℝ} {m : ℕ} {x y : ℝ → E} {u v : ℝ → U}

/-- A sufficient link between the constrained physical levels on two
adjacent domains. The terminal residual need not survive a command change. -/
def LayerLink (h : ℝ → ℝ) (α : ℕ → ℝ → ℝ) (m : ℕ) (J K : Set ℝ) (a : ℝ) : Prop :=
  ∀ i < m, physicalLevel h α J i a ≤ physicalLevel h α K i a

theorem LayerLink.transfer {h : ℝ → ℝ} (link : LayerLink h α m J K a)
    (hs : ∀ i < m, 0 ≤ physicalLevel h α J i a) :
    ∀ i < m, 0 ≤ physicalLevel h α K i a :=
  fun i hi ↦ (hs i hi).trans (link i hi)

/-- Check a common representation of the lower HOCBF levels by plant
state functions. Only the derivatives strictly below the last constraint
must be independent of the command. -/
structure StateLayers (F : E → U → E) (g : E → ℝ) (α : ℕ → ℝ → ℝ)
    (m : ℕ) (D : Set E) (ψ : ℕ → E → ℝ) : Prop where
  root : ψ 0 = g
  smooth : ∀ i, i + 1 < m → ∀ z ∈ D, DifferentiableAt ℝ (ψ i) z
  lower : ∀ i, i + 1 < m → ∀ z ∈ D, ∀ w,
    rate F (ψ i) z w + α i (ψ i z) = ψ (i + 1) z

variable {ψ : ℕ → E → ℝ}

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
/-- On each side the physical recursion equals the same state functions. -/
theorem StateLayers.eq_on (L : StateLayers F g α m D ψ)
    (run : IsSolutionOn (fun p ↦ F p.2 (u p.1)) x J)
    (hx : MapsTo x J D) (hJ : UniqueDiffOn ℝ J) {i : ℕ} (hi : i < m) :
    EqOn (physicalLevel (g ∘ x) α J i) (ψ i ∘ x) J := by
  induction i with
  | zero => rw [physicalLevel, L.root]; exact fun _ _ ↦ rfl
  | succ i ih =>
    intro t ht
    have eq := ih (by omega)
    have hd := (L.smooth i hi _ (hx ht)).hasFDerivAt.comp_hasDerivWithinAt t (run t ht)
    simp only [physicalLevel]
    rw [derivWithin_congr eq (eq ht), eq ht, hd.derivWithin (hJ t ht)]
    exact L.lower i hi _ (hx ht) _

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
/-- Resetting the model cannot change common physical state functions. -/
theorem StateLayers.link (L : StateLayers F g α m D ψ)
    (old : IsSolutionOn (fun p ↦ F p.2 (u p.1)) x J)
    (new : IsSolutionOn (fun p ↦ F p.2 (v p.1)) x K)
    (hx : MapsTo x J D) (hx' : MapsTo x K D)
    (hJ : UniqueDiffOn ℝ J) (hK : UniqueDiffOn ℝ K) (ha : a ∈ J) (ha' : a ∈ K) :
    LayerLink (g ∘ x) α m J K a := by
  intro i hi
  rw [L.eq_on old hx hJ hi ha, L.eq_on new hx' hK hi ha']

omit [NormedSpace ℝ U] in
/-- For order two, the plant degree itself identifies the two constrained
levels. The trajectory may only have one-sided derivatives at the switch. -/
theorem LayerLink.two (hd : HasInputDegreeOn F g D 2)
    (old : IsSolutionOn (fun p ↦ F p.2 (u p.1)) x J)
    (new : IsSolutionOn (fun p ↦ F p.2 (v p.1)) x K)
    (hx : MapsTo x J D) (hx' : MapsTo x K D)
    (hJ : UniqueDiffOn ℝ J) (hK : UniqueDiffOn ℝ K) (ha : a ∈ J) (ha' : a ∈ K) :
    LayerLink (g ∘ x) α 2 J K a := by
  intro i hi
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact le_rfl
  · have e := hd.iteratedDerivWithin_eq old hx hJ (show 1 < 2 by decide) ha
    have f := hd.iteratedDerivWithin_eq new hx' hK (show 1 < 2 by decide) ha'
    rw [iteratedDerivWithin_one] at e f
    simp only [physicalLevel, e, f, le_refl]

/-- With state synchronization, strict high-order restart requires both
the post-switch rate test and the remaining derivative tests. -/
theorem high_inside_reset_iff {A B : ControlAffineSystem E U} {z δ : E}
    {c : ι → E →L[ℝ] ℝ} {w s : ι → ℝ} {d : ℕ → ι → ℝ}
    (hm : 0 < m) (reset : IsModelReset A B (x a) z (y a) δ)
    (run : IsJointRunOn F B u x y J) (hJ : UniqueDiffOn ℝ J) (ha : a ∈ J)
    (hw : ∀ i, 0 < w i) (hs : ∀ i, 0 < s i) :
    (highObserve (m := m) c x y J a w d s).Inside a ↔
      (∀ i, |c i (errorRate F B (x a) (y a) (u a))| < d 1 i) ∧
      ∀ k, 2 ≤ k → k ≤ m → ∀ i, |c i (iteratedDerivWithin k (stateError x y) J a)| < d k i := by
  rw [inside_highObserve_iff]
  have h1 := derivWithin_stateError run hJ ha
  constructor
  · intro h
    exact ⟨by simpa only [iteratedDerivWithin_one, h1] using h.2.1 1 le_rfl hm,
      fun k hk ↦ h.2.1 k (by omega)⟩
  · rintro ⟨hr, hh⟩
    refine ⟨fun i ↦ ?_, ?_, fun i ↦ ?_⟩
    · simpa only [stateError, reset.zero_error, map_zero, abs_zero] using hw i
    · intro k hk hk'
      rcases hk.eq_or_lt with rfl | hl
      · simpa only [iteratedDerivWithin_one, h1] using hr
      · exact hh k hl hk'
    · simpa only [sub_self, map_zero, abs_zero] using hs i

end SafeAutonomyCBF.EventDriven
