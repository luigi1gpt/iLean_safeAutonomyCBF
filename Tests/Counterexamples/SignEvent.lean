module

import ILeanSafeAutonomyCBF.EventDriven.Hold
import ILeanSafeAutonomyCBF.EventDriven.Seven
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexample 150. Departure from a zero coefficient in §7.2.3

Two planar integrators and their exact models use constant commands.
The safety output is the squared Euclidean separation minus one, spelled
out in coordinates on the product space. Its first input column starts
at zero while the second column stays nonzero. Only the existence of a
least positive-delay event under the literal sign rule is contradicted.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven

namespace Counterexamples.SignEvent

noncomputable section

abbrev E := ℝ × ℝ

def S : ControlAffineSystem E E where
  f _ := 0
  g _ := ContinuousLinearMap.id ℝ E
  inputs := univ
  closed_inputs := isClosed_univ
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def coord : Bool → E →L[ℝ] ℝ
  | false => ContinuousLinearMap.fst ℝ ℝ ℝ
  | true => ContinuousLinearMap.snd ℝ ℝ ℝ

def dir : Bool → E
  | false => (1, 0)
  | true => (0, 1)

def x (t : ℝ) : E := (t, 2)
def y (_ : ℝ) : E := 0

def sep (z p : E) := (z.1 - p.1) ^ 2 + (z.2 - p.2) ^ 2 - 1

/-- The derivative uses the real pair of states and the ego model gain. -/
def col (i : Bool) (t : ℝ) :=
  fderiv ℝ (fun z ↦ sep z (y t)) (x t) (S.g (x t) (dir i))

theorem coordinates :
    CoordinatesMatch (field S) S coord univ univ (fun _ ↦ 1) := by
  have hd (i : Bool) : S.HasRelativeDegreeOn (coord i) univ 1 := by
    refine hasRelativeDegreeOn_one_iff.mpr
      ⟨univ_nonempty, fun z _ ↦ (coord i).differentiableAt, ?_⟩
    intro z _ h
    rw [lieG, (coord i).hasFDerivAt.fderiv] at h
    have hu := DFunLike.congr_fun h (1, 1)
    cases i <;> exact one_ne_zero hu
  refine ⟨⟨inferInstance, inferInstance, ⟨?_, ?_⟩, fun i ↦
    hasInputDegreeOn_field_iff.mpr (hd i)⟩, hd⟩
  · intro z w h
    exact Prod.ext (congrFun h false) (congrFun h true)
  · intro w
    refine ⟨(w false, w true), ?_⟩
    funext i
    cases i <;> rfl

theorem ego_run : IsJointRunOn (field S) S (fun _ ↦ dir false) x x univ := by
  have h (t : ℝ) : HasDerivAt x (field S (x t) (dir false)) t := by
    simp only [field, S, zero_add, ContinuousLinearMap.id_apply]
    exact (hasDerivAt_id' t).prodMk (hasDerivAt_const t (2 : ℝ))
  exact ⟨fun _ _ ↦ mem_univ _, fun t _ ↦ (h t).hasDerivWithinAt,
    fun t _ ↦ (h t).hasDerivWithinAt⟩

theorem neighbor_run : IsJointRunOn (field S) S (fun _ ↦ 0) y y univ := by
  have h (t : ℝ) : HasDerivAt y (field S (y t) 0) t := by
    simp only [field, S, map_zero, add_zero]
    exact hasDerivAt_const t (0 : E)
  exact ⟨fun _ _ ↦ mem_univ _, fun t _ ↦ (h t).hasDerivWithinAt,
    fun t _ ↦ (h t).hasDerivWithinAt⟩

theorem derivative (z p v : E) :
    fderiv ℝ (fun r ↦ sep r p) z v =
      2 * (z.1 - p.1) * v.1 + 2 * (z.2 - p.2) * v.2 := by
  have hx := ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).sub_const p.1).pow 2
  have hy := ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).sub_const p.2).pow 2
  unfold sep
  erw [((hx.add hy).sub_const 1).fderiv]
  norm_num

theorem columns (t : ℝ) : col false t = 2 * t ∧ col true t = 4 := by
  simp only [col, derivative]
  norm_num [dir, x, y, S]

/-- For a fixed neighbor at the origin the entire row is nonzero in
an open domain containing the whole trajectory. -/
theorem degree : S.HasRelativeDegreeOn (fun z ↦ sep z 0) {z | 0 < z.2} 1 := by
  refine hasRelativeDegreeOn_one_iff.mpr ⟨⟨x 0, by change (0 : ℝ) < 2; norm_num⟩, ?_, ?_⟩
  · intro z _
    have hx := ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).sub_const (0 : E).1).pow 2
    have hy := ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).sub_const (0 : E).2).pow 2
    exact ((hx.add hy).sub_const 1).differentiableAt
  · intro z hz h
    have hv := DFunLike.congr_fun h (dir true)
    simp only [lieG, ContinuousLinearMap.comp_apply, derivative] at hv
    norm_num [dir, S] at hv
    exact (show 0 < z.2 from hz).ne' hv

theorem safe (t : ℝ) :
    sep (x t) (y t) = t ^ 2 + 3 ∧ 0 < sep (x t) (y t) ∧
      0 < col false t + sep (x t) (y t) := by
  have he : sep (x t) (y t) = t ^ 2 + 3 := by simp [sep, x, y]; ring
  rw [(columns t).1, he]
  exact ⟨rfl, by nlinarith [sq_nonneg t], by nlinarith [sq_nonneg (t + 1)]⟩

def monitor (p : ℝ → E) (u : E) :=
  observe coord (field S) S p p u 0 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)

def ego := monitor x (dir false)
def neighbor := monitor y 0

/-- Errors and velocity errors vanish. The first displacement threshold
is reached only at t = 1. -/
theorem inside {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ego.Inside t ∧ neighbor.Inside t := by
  have aux (p : ℝ → E) (u : E) (hs : ∀ i, |coord i (p t - p 0)| < 1) :
      (monitor p u).Inside t := by
    exact ⟨by simp [monitor, observe, stateError],
      by simp [monitor, observe, errorRate], hs⟩
  refine ⟨aux x _ ?_, aux y _ ?_⟩
  · rintro (_ | _)
    · simpa [x, coord, abs_of_nonneg ht.1] using ht.2
    · norm_num [x, coord]
  · simp [y]

def firstSix (t : ℝ) := ego.Hit t ∨ neighbor.Hit t

theorem first_six : FirstAfter firstSix 0 1 := by
  refine ⟨zero_lt_one, Or.inl (Or.inr (Or.inr ⟨false, ?_⟩)), ?_⟩
  · norm_num [ego, monitor, observe, coord, x]
  intro t ht
  obtain ⟨hx, hy⟩ := inside ⟨ht.1.le, ht.2⟩
  exact fun h ↦ Or.elim h hx.not_hit hy.not_hit

def allSeven (t : ℝ) := firstSix t ∨ ∃ i, EventDriven.SignEvent.Changed (col i) 0 t

theorem immediate {t : ℝ} (ht : 0 < t) : EventDriven.SignEvent.Changed (col false) 0 t := by
  unfold EventDriven.SignEvent.Changed
  rw [(columns t).1, (columns 0).1, Real.sign_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) ht)]
  norm_num

theorem no_first : ¬ ∃ t, FirstAfter allSeven 0 t := by
  rintro ⟨t, ht⟩
  obtain ⟨s, hs, hst⟩ := exists_between ht.1
  exact ht.2.2 s ⟨hs, hst⟩ (.inr ⟨false, immediate hs⟩)

theorem counterexample150 :
    CoordinatesMatch (field S) S coord univ univ (fun _ ↦ 1) ∧
    IsJointRunOn (field S) S (fun _ ↦ dir false) x x univ ∧
    IsJointRunOn (field S) S (fun _ ↦ 0) y y univ ∧
    S.HasRelativeDegreeOn (fun z ↦ sep z 0) {z | 0 < z.2} 1 ∧
    (∀ t, sep (x t) (y t) = t ^ 2 + 3 ∧ 0 < sep (x t) (y t) ∧
      0 < col false t + sep (x t) (y t)) ∧
    (∀ t, col false t = 2 * t ∧ col true t = 4) ∧
    FirstAfter firstSix 0 1 ∧
    (∀ t > 0, EventDriven.SignEvent.Changed (col false) 0 t) ∧
    ¬ ∃ t, FirstAfter allSeven 0 t :=
  ⟨coordinates, ego_run, neighbor_run, degree, safe, columns,
    first_six, fun _ ht ↦ immediate ht, no_first⟩

/-- Translate the same first column by one second to obtain a nonzero
initial coefficient. This isolates the sign guard from the six box events. -/
def crossing (t : ℝ) := col false (t - 1)

theorem crossing_value (t : ℝ) : crossing t = 2 * (t - 1) := (columns _).1

theorem crossing_regular : Continuous crossing := by
  rw [funext crossing_value]
  exact continuous_const.mul (continuous_id.sub continuous_const)

theorem first_zero : FirstAfter (EventDriven.SignEvent.Zero crossing) 0 1 := by
  refine ⟨zero_lt_one, ?_, ?_⟩
  · norm_num [EventDriven.SignEvent.Zero, crossing_value]
  · intro t ht he
    unfold EventDriven.SignEvent.Zero at he
    rw [crossing_value] at he
    linarith [ht.2]

/-- The first zero occurs at time one. Strict reversal is nonempty but
has no least positive time. The dwell estimate is exact with η = L = 2. -/
theorem crossing_semantics :
    FirstAfter (EventDriven.SignEvent.Changed crossing 0) 0 1 ∧
    (∀ t, EventDriven.SignEvent.Opposite crossing 0 t ↔ 1 < t) ∧
    (¬ ∃ t, FirstAfter (EventDriven.SignEvent.Opposite crossing 0) 0 t) ∧
    (2 : ℝ) / 2 ≤ 1 - 0 ∧ (2 : ℝ) / 2 = 1 - 0 := by
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩
  · apply (EventDriven.SignEvent.first_iff_zero crossing_regular.continuousOn
      (show crossing 0 ≠ 0 by norm_num [crossing_value])).mpr
    exact first_zero
  · intro t
    rw [EventDriven.SignEvent.Opposite, crossing_value, crossing_value]
    constructor <;> intro h <;> linarith
  · rintro ⟨_, ht⟩
    exact EventDriven.SignEvent.not_first_opposite crossing_regular.continuousOn ht
  · refine EventDriven.SignEvent.dwell_le (by norm_num [crossing_value]) (by norm_num)
      ?_ zero_le_one first_zero.2.1
    intro t ht
    rw [crossing_value, crossing_value, abs_le]
    constructor <;> linarith [ht.1]

/-- Use the library's seven-event union with one neighbor. The original
column trace has no first event. With no sign-dependent decisions, omitting
the sign guards restores the displacement contact at one. -/
theorem literal_vs_six :
    (¬ ∃ t, FirstAfter (seven ego (fun _ : Unit ↦ neighbor) col 0) 0 t) ∧
    FirstAfter (seven ego (fun _ : Unit ↦ neighbor) (fun _ : Empty ↦ crossing) 0) 0 1 := by
  have he : seven ego (fun _ : Unit ↦ neighbor) col 0 = allSeven := by
    funext t
    simp only [seven_eq_race, race, Monitor.pair_hit, exists_const, allSeven, firstSix, switches]
  have hs : seven ego (fun _ : Unit ↦ neighbor) (fun _ : Empty ↦ crossing) 0 = firstSix := by
    funext t
    simp [seven_eq_race, race, Monitor.pair_hit, switches, firstSix]
  rw [he, hs]
  exact ⟨no_first, first_six⟩

/-- When the reference column is nonzero, its first zero can coincide with
the model displacement hit. No tie-breaking order is assumed. -/
theorem tied_update : FirstAfter
    (seven ego (fun _ : Unit ↦ neighbor) (fun _ : Unit ↦ crossing) 0) 0 1 ∧
    ego.Hit 1 ∧ EventDriven.SignEvent.Zero crossing 1 := by
  have hx : ego.Hit 1 := Or.inr (Or.inr ⟨false, by norm_num [ego, monitor, observe, coord, x]⟩)
  refine ⟨⟨zero_lt_one, .inr (.inl hx), ?_⟩, hx, first_zero.2.1⟩
  rintro t ht (⟨_, h⟩ | h | ⟨_, h⟩)
  · exact first_six.2.2 t ht (.inr h)
  · exact first_six.2.2 t ht (.inl h)
  · exact crossing_semantics.1.2.2 t ht h

end

end Counterexamples.SignEvent
