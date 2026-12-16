module

import Examples.DoubleIntegrator
import ILeanSafeAutonomyCBF.HOCBF.Book
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 37: the mixed derivatives matter even under constant feedback

For q' = v, v' = u with |u| ≤ 1, take b = exp(t) (q + t) + 2 - t and both gains
equal to the identity. Under u = 0 the solution (−t, −1) satisfies the printed
inequality for all t ≥ 0 but loses ψ₁ ≥ 0 after t = 1 and b ≥ 0 after t = 2.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace HOCBFCounterexample

noncomputable section

abbrev Point := ℝ × ℝ × ℝ

def sys : ControlAffineSystem (ℝ × ℝ) ℝ :=
  { Examples.DoubleIntegrator.integrator with
    inputs := Icc (-1) 1
    closed_inputs := isClosed_Icc }

def b (p : Point) := Real.exp p.1 * (p.2.1 + p.1) + 2 - p.1
def gains (_ : ℕ) : ℝ → ℝ := id
def feedback (_ : Point) : ℝ := 0
def path (t : ℝ) : ℝ × ℝ := (-t, -1)

def db (p : Point) := Real.exp p.1 * (p.2.1 + p.1 + 1 + p.2.2) - 1
def spatial (p : Point) := Real.exp p.1 * p.2.2
def temporal (p : Point) := Real.exp p.1 * (p.2.1 + p.1 + 1) - 1
def first (p : Point) := db p + b p

/-! ## Space-time derivatives and their restrictions to slices -/

theorem smooth : ContDiff ℝ 2 b :=
  ((contDiff_fst.exp.mul (contDiff_snd.fst.add contDiff_fst)).add contDiff_const).sub
    contDiff_fst

theorem diff_b : Differentiable ℝ b := smooth.differentiable (by norm_num)

theorem diff_db : Differentiable ℝ db :=
  (differentiable_fst.exp.mul (((differentiable_snd.fst.add differentiable_fst).add
    (differentiable_const _)).add differentiable_snd.snd)).sub (differentiable_const _)

theorem diff_first : Differentiable ℝ first := diff_db.add diff_b

theorem diff_spatial : Differentiable ℝ spatial := differentiable_fst.exp.mul differentiable_snd.snd

theorem diff_temporal : Differentiable ℝ temporal :=
  (differentiable_fst.exp.mul ((differentiable_snd.fst.add differentiable_fst).add
    (differentiable_const _))).sub (differentiable_const _)

theorem d_b (p d : Point) :
    fderiv ℝ b p d = Real.exp p.1 * (d.1 * (p.2.1 + p.1) + d.2.1 + d.1) - d.1 := by
  have ht := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have hz := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  have h := ((ht.exp.mul (hz.fst.add ht)).add_const 2).sub ht
  erw [h.fderiv]
  simp
  ring

theorem d_db (p d : Point) :
    fderiv ℝ db p d =
      Real.exp p.1 * (d.1 * (p.2.1 + p.1 + 1 + p.2.2) + d.2.1 + d.1 + d.2.2) := by
  have ht := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have hz := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  have h := (ht.exp.mul (((hz.fst.add ht).add_const 1).add hz.snd)).sub_const 1
  erw [h.fderiv]
  simp
  ring

theorem d_spatial (p d : Point) :
    fderiv ℝ spatial p d = Real.exp p.1 * (d.1 * p.2.2 + d.2.2) := by
  have ht := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have hz := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  erw [(ht.exp.mul hz.snd).fderiv]
  simp
  ring

theorem d_temporal (p d : Point) :
    fderiv ℝ temporal p d = Real.exp p.1 * (d.1 * (p.2.1 + p.1 + 1) + d.2.1 + d.1) := by
  have ht := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have hz := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  erw [((ht.exp.mul ((hz.fst.add ht).add_const 1)).sub_const 1).fderiv]
  simp
  ring

theorem d_first (p d : Point) :
    fderiv ℝ first p d = fderiv ℝ db p d + fderiv ℝ b p d := by
  rw [show first = db + b from rfl, fderiv_add (diff_db p) (diff_b p)]
  rfl


theorem state_slice {g : Point → ℝ} {p : Point} (hg : DifferentiableAt ℝ g p) (v : ℝ × ℝ) :
    fderiv ℝ (fun z ↦ g (p.1, z)) p.2 v = fderiv ℝ g p (0, v) := by
  have h : fderiv ℝ (fun z ↦ g (p.1, z)) p.2 =
      (fderiv ℝ g p).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) :=
    (hg.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).fderiv
  rw [h]
  rfl

theorem time_slice {g : Point → ℝ} {p : Point} (hg : DifferentiableAt ℝ g p) :
    fderiv ℝ (fun t ↦ g (t, p.2)) p.1 1 = fderiv ℝ g p (1, 0) := by
  have h : fderiv ℝ (fun t ↦ g (t, p.2)) p.1 =
      (fderiv ℝ g p).comp (ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ)) :=
    (hg.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)).fderiv
  rw [h]
  rfl

/-! ## A global solution and forward completeness under zero control -/

theorem feedback_lipschitz : LipschitzWith 0 feedback := LipschitzWith.const _

theorem field_eq (p : Point) : sys.closedLoop feedback p = (p.2.2, 0) := by
  simp [closedLoop, feedback, sys, Examples.DoubleIntegrator.integrator]

theorem solution : IsSolutionFrom (sys.closedLoop feedback) path 0 := by
  intro t _
  rw [field_eq]
  simpa [path] using! (((hasDerivAt_id' t).neg).prodMk
    (hasDerivAt_const t (-1 : ℝ))).hasDerivWithinAt (s := Ici 0)

theorem complete : IsForwardComplete (sys.closedLoop feedback) := by
  intro z
  refine ⟨fun t ↦ (z.1 + t * z.2, z.2), ?_, by simp⟩
  intro t _
  rw [field_eq]
  simpa using ((((hasDerivAt_id' t).mul_const z.2).const_add z.1).prodMk
    (hasDerivAt_const t z.2)).hasDerivWithinAt (s := Ici 0)


/-! ## Relative degree and both lower levels -/

theorem drift : totalDerivative sys.timeDrift b = db := by
  funext p
  change fderiv ℝ b p (1, p.2.2, 0) = _
  simp [d_b, db]
  ring

theorem spatial_eq : sys.timeLieF b = spatial := by
  funext p
  change fderiv ℝ (fun z ↦ b (p.1, z)) p.2 (p.2.2, 0) = _
  simp [state_slice (diff_b p), d_b, spatial]

theorem spatial_second (p : Point) : sys.timeLieF spatial p = 0 := by
  change fderiv ℝ (fun z ↦ spatial (p.1, z)) p.2 (p.2.2, 0) = _
  simp [state_slice (diff_spatial p), d_spatial]

theorem input_zero (p : Point) : sys.timeLieG b p = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  change fderiv ℝ (fun z ↦ b (p.1, z)) p.2 (0, u) = 0
  simp [state_slice (diff_b p), d_b]

theorem input_db (p : Point) (u : ℝ) : sys.timeLieG db p u = Real.exp p.1 * u := by
  change fderiv ℝ (fun z ↦ db (p.1, z)) p.2 (0, u) = _
  simp [state_slice (diff_db p), d_db]

theorem input_first (p : Point) (u : ℝ) : sys.timeLieG first p u = Real.exp p.1 * u := by
  change fderiv ℝ (fun z ↦ first (p.1, z)) p.2 (0, u) = _
  simp [state_slice (diff_first p), d_first, d_db, d_b]

theorem input_spatial (p : Point) (u : ℝ) : sys.timeLieG spatial p u = Real.exp p.1 * u := by
  change fderiv ℝ (fun z ↦ spatial (p.1, z)) p.2 (0, u) = _
  simp [state_slice (diff_spatial p), d_spatial]

theorem input_ne_zero {g : Point → ℝ} {p : Point}
    (h : ∀ u, sys.timeLieG g p u = Real.exp p.1 * u) : sys.timeLieG g p ≠ 0 := by
  intro hz
  have h1 := h 1
  rw [hz, zero_apply, mul_one] at h1
  exact (Real.exp_pos _).ne h1

theorem degree : sys.HasTimeRelativeDegreeOn b (Ici 0 ×ˢ univ) 2 := by
  refine ⟨⟨(0, 0, 0), le_rfl, mem_univ _⟩, zero_lt_two, ?_, ?_, ?_⟩
  · intro i hi p _
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact diff_b p
    · change DifferentiableAt ℝ (totalDerivative sys.timeDrift b) p
      rw [drift]
      exact diff_db p
  · intro i hi p _
    obtain rfl : i = 0 := by omega
    exact input_zero p
  · intro p _
    change sys.timeLieG (totalDerivative sys.timeDrift b) p ≠ 0
    rw [drift]
    exact input_ne_zero (input_db p)


theorem psi_one : sys.hocbfPsi b gains 1 = first := by
  change (fun p ↦ totalDerivative sys.timeDrift b p + b p) = _
  rw [drift]
  rfl

theorem chain : sys.HasHOCBFChain b gains 2 0 := by
  refine ⟨degree, fun _ _ _ ↦ smooth.contDiffAt, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact Or.inr ⟨⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩,
      strictMono_id.strictMonoOn _, rfl⟩, differentiable_id.differentiableOn⟩
  · intro i hi t _ z
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact diff_b _
    · rw [psi_one]
      exact diff_first _
  · intro i hi t _ z
    obtain rfl : i = 0 := by omega
    exact input_zero _
  · intro t _ z
    change sys.timeLieG (sys.hocbfPsi b gains 1) (t, z) =
      sys.timeLieG (totalDerivative sys.timeDrift b) (t, z)
    rw [psi_one, drift]
    exact ContinuousLinearMap.ext fun u ↦ (input_first _ u).trans (input_db _ u).symm

/-! ## The full recurrence, failure of the supremum test and exit -/

/-- Full recurrence. The term proportional to velocity has coefficient 4 exp(t). -/
theorem true_value (p : Point) (u : ℝ) :
    sys.hocbfValue b gains 2 p u =
      Real.exp p.1 * (4 * (p.2.1 + p.1 + 1 + p.2.2) + u) - p.1 := by
  change fderiv ℝ (sys.hocbfPsi b gains 1) p (1, p.2.2, 0) +
    sys.hocbfPsi b gains 1 p + sys.timeLieG (sys.hocbfPsi b gains 1) p u = _
  rw [psi_one, input_first, d_first, d_db, d_b]
  simp only [first, db, b]
  ring

theorem mem_iff (t : ℝ) (z : ℝ × ℝ) :
    z ∈ sys.hocbfRegion b gains 2 t ↔ 0 ≤ b (t, z) ∧ 0 ≤ first (t, z) := by
  rw [mem_hocbfRegion_iff]
  constructor
  · intro h
    exact ⟨h 0 zero_lt_two, psi_one ▸ h 1 (by decide)⟩
  · intro h i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact h.1
    · rw [psi_one]
      exact h.2

/-- The recursive supremum test fails even at a point with both levels positive. -/
theorem not_recursive : ¬ sys.IsHOCBFWith b gains 2 0 := by
  intro h
  have hz : ((1, -3) : ℝ × ℝ) ∈ sys.hocbfRegion b gains 2 0 := by
    norm_num [mem_iff, first, db, b]
  obtain ⟨u, hu, _⟩ := h.exists_isMaxOn isCompact_Icc le_rfl hz
  have hmax : u ≤ 1 := hu.1.2
  have hval := hu.2
  rw [true_value] at hval
  norm_num at hval
  linarith

theorem b_path (t : ℝ) : b (t, path t) = 2 - t := by simp [b, path]

theorem first_path (t : ℝ) : first (t, path t) = 1 - t := by
  simp [first, db, b, path]
  ring

theorem initial : b (0, path 0) = 2 ∧ sys.hocbfPsi b gains 1 (0, path 0) = 1 := by
  simp [psi_one, first_path, b_path]

theorem path_in_region (t : ℝ) : path t ∈ sys.hocbfRegion b gains 2 t ↔ t ≤ 1 := by
  rw [mem_iff, b_path, first_path]
  constructor
  · exact fun h ↦ sub_nonneg.mp h.2
  · exact fun h ↦ ⟨by linarith, sub_nonneg.mpr h⟩

theorem true_path (t : ℝ) : sys.hocbfValue b gains 2 (t, path t) 0 = -t := by
  simp [true_value, path]

theorem exits : path 2 ∉ sys.hocbfRegion b gains 2 2 := by norm_num [path_in_region]

theorem barrier_negative : b (3, path 3) < 0 := by norm_num [b_path]

theorem not_invariant :
    ¬ IsTimeVaryingInvariantFrom (sys.closedLoop feedback) (sys.hocbfRegion b gains 2) 0 :=
  fun h ↦ exits (h path solution ((path_in_region 0).mpr zero_le_one) 2 zero_le_two)


/-! ## The printed expansion, its mixed derivative error and its input set -/

theorem temporal_eq : timePartial b = temporal := by
  funext p
  simp [timePartial, time_slice (diff_b p), d_b, temporal]

theorem temporal_second (p : Point) :
    timePartial temporal p = Real.exp p.1 * (p.2.1 + p.1 + 2) := by
  simp [timePartial, time_slice (diff_temporal p), d_temporal]
  ring

theorem mixed (p : Point) :
    timePartial (sys.timeLieF b) p = Real.exp p.1 * p.2.2 ∧
    sys.timeLieF (timePartial b) p = Real.exp p.1 * p.2.2 := by
  rw [spatial_eq, temporal_eq]
  constructor
  · simp [timePartial, time_slice (diff_spatial p), d_spatial]
  · change fderiv ℝ (fun z ↦ temporal (p.1, z)) p.2 (p.2.2, 0) = _
    simp [state_slice (diff_temporal p), d_temporal]

theorem book_value (p : Point) (u : ℝ) :
    sys.bookValue b gains 2 p u =
      Real.exp p.1 * u + 2 * first p + 2 * (Real.exp p.1 - 1) + p.1 := by
  rw [bookValue_two, show gains 0 ∘ b = b from rfl, spatial_eq, temporal_eq, spatial_second,
    temporal_second, input_spatial, psi_one]
  simp only [gains, id_eq, spatial, temporal, first, db, b]
  ring

theorem gap (p : Point) (u : ℝ) :
    sys.hocbfValue b gains 2 p u = sys.bookValue b gains 2 p u +
      2 * Real.exp p.1 * p.2.2 := by
  have hg : sys.timeLieG (sys.hocbfPsi b gains 1) p = sys.timeLieG (sys.timeLieF b) p := by
    rw [psi_one, spatial_eq]
    exact ContinuousLinearMap.ext fun u ↦ (input_first _ u).trans (input_spatial _ u).symm
  rw [hocbfValue_two_eq_bookValue_add_mixed (S := sys) (α := gains) (p := p) diff_b
    (by rw [temporal_eq]; exact diff_temporal p) (by rw [spatial_eq]; exact diff_spatial p)
    (diff_b p) hg, (mixed p).1, (mixed p).2]
  ring

theorem book_path (t : ℝ) : sys.bookValue b gains 2 (t, path t) 0 = 2 * Real.exp t - t := by
  rw [book_value, first_path]
  simp only
  ring

theorem book_path_pos (t : ℝ) : 0 < sys.bookValue b gains 2 (t, path t) 0 := by
  rw [book_path]
  linarith [Real.add_one_le_exp t, Real.exp_pos t]


theorem admissible : (0 : ℝ) ∈ sys.inputs := by
  change (0 : ℝ) ∈ Icc (-1) 1
  norm_num

theorem on_region (t : ℝ) (ht : 0 ≤ t) (z : ℝ × ℝ) (hz : z ∈ sys.hocbfRegion b gains 2 t) :
    feedback (t, z) ∈ sys.bookInputs b gains 2 (t, z) := by
  refine ⟨admissible, ?_⟩
  rw [book_value]
  simp only [feedback, mul_zero, zero_add]
  linarith [Real.add_one_le_exp t, ((mem_iff t z).mp hz).2]

theorem on_path (t : ℝ) : feedback (t, path t) ∈ sys.bookInputs b gains 2 (t, path t) :=
  ⟨admissible, (book_path_pos t).le⟩

theorem fails_recursive_input (t : ℝ) (ht : 0 < t) :
    feedback (t, path t) ∉ sys.hocbfInputs b gains 2 (t, path t) := by
  intro h
  have hv : 0 ≤ sys.hocbfValue b gains 2 (t, path t) 0 := h.2
  rw [true_path] at hv
  exact (neg_lt_zero.mpr ht).not_ge hv

theorem pure_regular : sys.HasBookDerivatives b gains 2 0 := by
  have base (t : ℝ) (z : ℝ × ℝ) :
      DifferentiableAt ℝ (fun w ↦ b (t, w)) z ∧ DifferentiableAt ℝ (fun s ↦ b (s, z)) t :=
    ⟨(diff_b (t, z)).fun_comp' z (hasFDerivAt_prodMk_right t z).differentiableAt,
      (diff_b (t, z)).fun_comp' t (hasFDerivAt_prodMk_left t z).differentiableAt⟩
  constructor
  · intro j hj t _ z
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact base t z
    · change DifferentiableAt ℝ (fun w ↦ sys.timeLieF b (t, w)) z ∧
        DifferentiableAt ℝ (fun s ↦ timePartial b (s, z)) t
      rw [spatial_eq, temporal_eq]
      exact ⟨(diff_spatial (t, z)).fun_comp' z (hasFDerivAt_prodMk_right t z).differentiableAt,
        (diff_temporal (t, z)).fun_comp' t (hasFDerivAt_prodMk_left t z).differentiableAt⟩
  · intro i hi j hj t _ z
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    exact base t z

theorem certificate : sys.IsBookHOCBFWith b gains 2 0 := by
  refine isBookHOCBFWith_of_inputs chain pure_regular ?_ fun t ht z hz ↦ ⟨_, on_region t ht z hz⟩
  intro t _ z _
  change sys.timeLieG (sys.timeLieF b) (t, z) ≠ 0
  rw [spatial_eq]
  exact input_ne_zero (input_spatial _)

/-- Under the printed expansion, even a globally Lipschitz feedback that passes
(3.7) throughout the intersection and along the entire solution can fail to
preserve the intersection. The same gains fail the recursive definition. -/
theorem counterexample :
    sys.IsBookHOCBFWith b gains 2 0 ∧ ¬ sys.IsHOCBFWith b gains 2 0 ∧
    LipschitzWith 0 feedback ∧ IsForwardComplete (sys.closedLoop feedback) ∧
    (∀ t ≥ 0, ∀ z ∈ sys.hocbfRegion b gains 2 t,
      feedback (t, z) ∈ sys.bookInputs b gains 2 (t, z)) ∧
    IsSolutionFrom (sys.closedLoop feedback) path 0 ∧ path 0 ∈ sys.hocbfRegion b gains 2 0 ∧
    (∀ t ≥ 0, feedback (t, path t) ∈ sys.bookInputs b gains 2 (t, path t)) ∧
    path 2 ∉ sys.hocbfRegion b gains 2 2 ∧ b (3, path 3) < 0 ∧
    ¬ IsTimeVaryingInvariantFrom (sys.closedLoop feedback) (sys.hocbfRegion b gains 2) 0 :=
  ⟨certificate, not_recursive, feedback_lipschitz, complete, on_region, solution,
    (path_in_region 0).mpr zero_le_one, fun t _ ↦ on_path t, exits, barrier_negative, not_invariant⟩

end

end HOCBFCounterexample
