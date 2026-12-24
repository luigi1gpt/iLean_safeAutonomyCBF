module

import ILeanSafeAutonomyCBF.Adaptive.PACBF
import all Tests.Counterexamples.HOBF
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Counterexample 119. Contact with an unbounded terminal penalty

At order one the auxiliary block is empty. The integrator with a compact
control box admits a PACBF certificate for every nonnegative parameter.
The actual Lipschitz feedback meets the last inequality at equality.
The terminal weight is finite at each point but unbounded near contact.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.PACBF

namespace Counterexamples.PACBFContact

noncomputable section

abbrev Z := Fin 0 → ℝ

def S : ControlAffineSystem ℝ ℝ where
  f _ := 0
  g _ := ContinuousLinearMap.id ℝ ℝ
  inputs := Icc (-2) 2
  closed_inputs := isClosed_Icc
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def A : ControlAffineSystem Z Z where
  f _ := 0
  g _ := 0
  inputs := univ
  closed_inputs := isClosed_univ
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def D : Data ℝ Z := ⟨1, id, fun _ _ ↦ 0, fun _ ↦ id, fun _ _ ↦ id⟩

theorem row (y : ℝ × Z) (r : ℝ) (w : ℝ × Z) :
    value S A D y r w = w.1 + r * y.1 := by
  change (joint S A).lieF Prod.fst y + (joint S A).lieG Prod.fst y w + r * y.1 = _
  rw [lieF, lieG, (hasFDerivAt_fst (𝕜 := ℝ) (p := y)).fderiv]
  change 0 + 0 + w.1 + r * y.1 = _
  simp

theorem admissible (t : ℝ) (y : ℝ × Z) {w : ℝ × Z}
    (h : w.1 ∈ Icc (-2 : ℝ) 2) : w ∈ decisions S A D t y.2 := by
  refine ⟨h, mem_univ _, ?_⟩
  intro j hj
  change j + 1 < 1 at hj
  omega

/-- The same action witnesses the supremum for all r ≥ 0 on the region. -/
theorem certificate : IsPACBFWith S A D (value S A D) 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply hasRelativeDegreeOn_one_iff.mpr
    refine ⟨univ_nonempty, fun _ _ ↦ differentiableAt_id, ?_⟩
    intro z _ he
    have h : S.lieG id z 1 = 0 := DFunLike.congr_fun he 1
    simp [lieG, S, fderiv_id] at h
  · intro j hj
    change j + 1 < 1 at hj
    omega
  · exact fun _ _ ↦ ⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩, strictMono_id.strictMonoOn _, rfl⟩
  · intro j hj
    change j + 1 < 1 at hj
    omega
  · intro t _ y hy r hr
    apply sup_nonneg_of_mem (D := D) (w := (0, 0))
    refine ⟨admissible t y (by norm_num), ?_⟩
    rw [row, zero_add]
    exact mul_nonneg hr (hy 0 Nat.one_pos)

example : IsPACBF S A id (fun _ _ ↦ 0) 1 0 :=
  ⟨D.α, D.β, certificate⟩

theorem regular : Regular S A D := by
  constructor
  · intro j hj
    change j < 1 at hj
    obtain rfl : j = 0 := by omega
    exact differentiable_fst
  · intro j hj
    change j + 1 < 1 at hj
    omega

theorem signs : Signs D :=
  ⟨fun _ _ _ hx ↦ hx.le, fun _ _ _ _ _ hx ↦ hx.le⟩

theorem printed_row : printed S A D (fun _ ↦ 0) = value S A D := by
  funext y c w
  rw [row]
  simp [printed, leadingDrift, leadingInput, D, iteratedLieF, lieG, lieF,
    psi, S, fderiv_id]

theorem printed_certificate : IsBookPACBFWith S A D (fun _ ↦ 0) 0 := by
  unfold IsBookPACBFWith
  rw [printed_row]
  exact certificate

def x (t : ℝ) : ℝ := max (1 - t) 0 ^ 2

def u (t : ℝ) : ℝ := -2 * max (1 - t) 0

def r (t : ℝ) : ℝ := if t < 1 then 2 / (1 - t) else 0

def k (z : ℝ × (ℝ × Z)) : ℝ × Z := (u z.1, 0)

def path (t : ℝ) : ℝ × Z := (x t, 0)

theorem lipschitz : ∃ K, LipschitzWith K k := by
  have hm := ((LipschitzWith.const (1 : ℝ)).sub
    (LipschitzWith.prod_fst (α := ℝ) (β := ℝ × Z))).max_const 0
  let L := (-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  exact ⟨_, (L.lipschitzWith.comp hm).prodMk (LipschitzWith.const (0 : Z))⟩

theorem x_deriv (t : ℝ) : HasDerivAt x (u t) t := by
  have h := (HOBFCounterexample.square_deriv (1 - t)).comp t
    ((hasDerivAt_id' t).const_sub 1)
  unfold x u
  simpa only [Function.comp_def, mul_neg_one, neg_mul] using h

theorem solution : IsSolution ((joint S A).closedLoop k) path := by
  intro t _
  change HasDerivWithinAt path (0 + 0 + u t, (0 : Z) + 0) (Ici 0) t
  rw [zero_add, zero_add, zero_add]
  exact ((x_deriv t).prodMk (hasDerivAt_const t (0 : Z))).hasDerivWithinAt

theorem initial : path 0 ∈ safe S A D 0 := by
  constructor
  · intro j hj
    change j < 1 at hj
    obtain rfl : j = 0 := by omega
    exact sq_nonneg _
  · intro j hj
    change j + 1 < 1 at hj
    omega

theorem u_box {t : ℝ} (ht : 0 ≤ t) : u t ∈ Icc (-2 : ℝ) 2 := by
  have hlo : 0 ≤ max (1 - t) 0 := le_max_right _ _
  have hhi : max (1 - t) 0 ≤ 1 := max_le (by linarith) zero_le_one
  unfold u
  constructor <;> linarith

theorem weight_nonneg (t : ℝ) : 0 ≤ r t := by
  unfold r
  split
  · exact div_nonneg (by norm_num) (sub_nonneg.mpr (le_of_lt ‹t < 1›))
  · exact le_rfl

theorem equality (t : ℝ) : value S A D (path t) (r t) (k (t, path t)) = 0 := by
  rw [row]
  change u t + r t * x t = 0
  rcases lt_or_ge t 1 with ht | ht
  · have hp := sub_pos.mpr ht
    unfold r x u
    rw [ite_eq_left ht, max_eq_left hp.le]
    field_simp
    ring
  · simp [r, x, u, not_lt.mpr ht, max_eq_right (sub_nonpos.mpr ht)]

theorem executes {t : ℝ} (ht : 0 ≤ t) :
    k (t, path t) ∈ PACBF.inputs S A D (value S A D) t (path t) (r t) :=
  ⟨admissible _ _ (u_box ht), (equality t).ge⟩

theorem contact (t : ℝ) : 0 < (path t).1 ↔ t < 1 := by
  change 0 < x t ↔ _
  rcases lt_or_ge t 1 with ht | ht
  · rw [x, max_eq_left (sub_nonneg.mpr ht.le)]
    exact iff_of_true (pow_pos (sub_pos.mpr ht) _) ht
  · simp [x, max_eq_right (sub_nonpos.mpr ht), not_lt.mpr ht]

/-- Even replacing r by any larger feasible selection cannot yield a
bounded terminal weight on [0,1]. The state and the input remain fixed. -/
theorem unbounded {p : ℝ → ℝ}
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ value S A D (path t) (p t) (k (t, path t)))
    (B : ℝ) : ∃ t ∈ Ico (0 : ℝ) 1, B < p t := by
  let d := 1 / (|B| + 1)
  have hd : 0 < d := one_div_pos.mpr (by linarith [abs_nonneg B])
  have hd' : d ≤ 1 := (div_le_iff₀ (by linarith [abs_nonneg B] : 0 < |B| + 1)).mpr
    (by linarith [abs_nonneg B])
  have ht : 1 - d ∈ Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr hd', sub_lt_self _ hd⟩
  refine ⟨1 - d, ht, ?_⟩
  have hw := hp _ ⟨ht.1, ht.2.le⟩
  rw [row] at hw
  change 0 ≤ u (1 - d) + p (1 - d) * x (1 - d) at hw
  unfold u x at hw
  rw [sub_sub_cancel, max_eq_left hd.le, sq, ← mul_assoc, ← add_mul] at hw
  have hl := nonneg_of_mul_nonneg_left hw hd
  rw [show d = 1 / (|B| + 1) from rfl, ← mul_div_assoc, mul_one] at hl
  have hbound := (le_div_iff₀ (by linarith [abs_nonneg B] : 0 < |B| + 1)).mp
    (show 2 ≤ p (1 - d) / (|B| + 1) by linarith)
  linarith [le_abs_self B, abs_nonneg B]

/-- Counterexample 119. Under the trajectory reading of (6.14), the
nonnegative last row gives nonnegative safety but permits finite contact. -/
theorem counterexample :
    IsPACBFWith S A D (value S A D) 0 ∧ IsBookPACBFWith S A D (fun _ ↦ 0) 0 ∧
    Regular S A D ∧ Signs D ∧ (∃ K, LipschitzWith K k) ∧
    IsSolution ((joint S A).closedLoop k) path ∧ path 0 ∈ safe S A D 0 ∧
    (path 0).1 = 1 ∧
    (∀ t ≥ 0, 0 ≤ r t ∧ k (t, path t) ∈ PACBF.inputs S A D
      (printed S A D (fun _ ↦ 0)) t (path t) (r t) ∧
      value S A D (path t) (r t) (k (t, path t)) = 0 ∧ 0 ≤ (path t).1) ∧
    (∀ B, ∃ t ∈ Ico (0 : ℝ) 1, B < r t) ∧
    (∀ t < 1, 0 < (path t).1) ∧ (∀ t ≥ 1, (path t).1 = 0) := by
  rw [printed_row]
  refine ⟨certificate, printed_certificate, regular, signs, lipschitz, solution, initial,
    ?_, fun t ht ↦ ⟨weight_nonneg t, executes ht, equality t, sq_nonneg _⟩,
    unbounded (fun t _ ↦ (equality t).ge), fun t ht ↦ (contact t).mpr ht, ?_⟩
  · norm_num [path, x]
  · intro t ht
    simp [path, x, max_eq_right (sub_nonpos.mpr ht)]

/-- No strict conclusion for every solution under merely pointwise
nonnegative weights, even with the full admissibility test along that solution. -/
theorem not_strict :
    ¬ (∀ (p : ℝ → ℝ) (y : ℝ → ℝ × Z),
       IsSolution ((joint S A).closedLoop k) y → y 0 ∈ safe S A D 0 → 0 < (y 0).1 →
       (∀ t ≥ 0, 0 ≤ p t) →
       (∀ t ≥ 0, k (t, y t) ∈ PACBF.inputs S A D (value S A D) t (y t) (p t)) →
       ∀ t ≥ 0, 0 < (y t).1) := by
  intro h
  exact lt_irrefl (1 : ℝ) ((contact 1).mp (h r path solution initial
    ((contact 0).mpr zero_lt_one) (fun t _ ↦ weight_nonneg t)
      (fun _ ht ↦ executes ht) 1 zero_le_one))

end

end Counterexamples.PACBFContact
