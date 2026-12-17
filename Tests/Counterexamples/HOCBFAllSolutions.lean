module

import all Tests.Counterexamples.HOCBF
import all Tests.Counterexamples.HOCBFOriginalScope
import all Tests.Counterexamples.HOCBFOrbit
import ILeanSafeAutonomyCBF.Dynamics.GlobalExistence
import ILeanSafeAutonomyCBF.HOCBF.ForwardInvariance
import Mathlib.Analysis.Normed.Operator.Prod

/-! # Counterexample 50: the printed constraint holds on every solution

Change only the drift of counterexample 37. Keep its output, gain functions,
input interval and constant feedback. The printed constraint loses its state
dependence, but the mixed derivatives still depend on velocity.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem HOCBFCounterexample

namespace HOCBFAllSolutions

noncomputable section

theorem original_scope : ¬ sys.SatisfiesBookInputsFrom b gains 2 0 feedback :=
  not_all_solutions

def f (z : ℝ × ℝ) : ℝ × ℝ := (z.2, -4 * z.1 - 2 * z.2 - 4)

theorem drift_lipschitz : ∃ K, LipschitzWith K f := by
  let q := ContinuousLinearMap.fst ℝ ℝ ℝ
  let v := ContinuousLinearMap.snd ℝ ℝ ℝ
  let A := v.prod ((-4 : ℝ) • q - (2 : ℝ) • v)
  have he : f = fun z ↦ A z - ((0, 4) : ℝ × ℝ) := by
    funext z
    ext <;> simp [A, v, q, f]
  rw [he]
  exact ⟨_, A.lipschitzWith.sub (LipschitzWith.const _)⟩

def S : ControlAffineSystem (ℝ × ℝ) ℝ :=
  { sys with f := f, drift_lip := drift_lipschitz.choose_spec.locallyLipschitz }

theorem field : S.closedLoop feedback = HOCBFOrbit.F := by
  funext p
  change f p.2 + S.g p.2 0 = f p.2
  rw [map_zero, add_zero]

theorem complete (a : ℝ) : IsForwardCompleteFrom (S.closedLoop feedback) a := by
  rw [field]
  obtain ⟨K, hK⟩ := drift_lipschitz
  exact isForwardCompleteFrom_of_lipschitz (K := K) (fun _ _ ↦ hK)
    (fun z ↦ (continuousOn_const (c := f z)))

theorem full_drift : totalDerivative S.timeDrift b = db := by
  funext p
  change fderiv ℝ b p (1, f p.2) = _
  simp [d_b, db, f]
  ring

theorem space : S.timeLieF b = spatial := by
  funext p
  change fderiv ℝ (fun z ↦ b (p.1, z)) p.2 (f p.2) = _
  simp [state_slice (diff_b p), d_b, spatial, f]

theorem level : S.hocbfPsi b gains 1 = first := by
  change (fun p ↦ totalDerivative S.timeDrift b p + b p) = _
  rw [full_drift]
  rfl

theorem same_region (t : ℝ) : S.hocbfRegion b gains 2 t = sys.hocbfRegion b gains 2 t := by
  ext z
  rw [mem_hocbfRegion_iff, mem_hocbfRegion_iff]
  have hs (i : ℕ) (hi : i < 2) : S.hocbfPsi b gains i = sys.hocbfPsi b gains i := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · rfl
    · rw [level, psi_one]
  exact ⟨fun h i hi ↦ by rw [← hs i hi]; exact h i hi,
    fun h i hi ↦ by rw [hs i hi]; exact h i hi⟩

theorem relative_degree : S.HasTimeRelativeDegreeOn b (Ici 0 ×ˢ univ) 2 := by
  refine ⟨⟨(0, 0, 0), le_rfl, mem_univ _⟩, zero_lt_two, ?_, ?_, ?_⟩
  · intro i hi p _
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact diff_b p
    · change DifferentiableAt ℝ (totalDerivative S.timeDrift b) p
      rw [full_drift]
      exact diff_db p
  · intro i hi p _
    obtain rfl : i = 0 := by omega
    exact input_zero p
  · intro p _
    change S.timeLieG (totalDerivative S.timeDrift b) p ≠ 0
    rw [full_drift]
    exact input_ne_zero (input_db p)

theorem new_chain : S.HasHOCBFChain b gains 2 0 := by
  refine ⟨relative_degree, chain.smooth, ?_, ?_, ?_, ?_⟩
  · intro i _
    exact Or.inr ⟨⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩,
      strictMono_id.strictMonoOn _, rfl⟩, differentiable_id.differentiableOn⟩
  · intro i hi t _ z
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact diff_b _
    · rw [level]
      exact diff_first _
  · intro i hi t _ z
    obtain rfl : i = 0 := by omega
    exact input_zero _
  · intro t _ z
    change S.timeLieG (S.hocbfPsi b gains 1) (t, z) =
      S.timeLieG (totalDerivative S.timeDrift b) (t, z)
    rw [level, full_drift]
    exact ContinuousLinearMap.ext fun u ↦ (input_first _ u).trans (input_db _ u).symm

theorem new_regular : S.HasBookDerivatives b gains 2 0 := by
  constructor
  · intro i hi t ht z
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact pure_regular.output 0 zero_lt_two t ht z
    · have h := pure_regular.output 1 (by decide) t ht z
      change DifferentiableAt ℝ (fun w ↦ sys.timeLieF b (t, w)) z ∧ _ at h
      change DifferentiableAt ℝ (fun w ↦ S.timeLieF b (t, w)) z ∧ _
      rwa [space, ← spatial_eq]
  · intro i hi j hj t ht z
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    exact pure_regular.output 0 zero_lt_two t ht z

theorem printed (p : Point) (u : ℝ) :
    S.bookValue b gains 2 p u = Real.exp p.1 * (4 * p.1 + u) - p.1 := by
  have h : S.timeLieF spatial p = Real.exp p.1 * (f p.2).2 := by
    change fderiv ℝ (fun z ↦ spatial (p.1, z)) p.2 (f p.2) = _
    simp [state_slice (diff_spatial p), d_spatial]
  have hg : S.timeLieG spatial p u = Real.exp p.1 * u := input_spatial p u
  rw [bookValue_two, show gains 0 ∘ b = b from rfl, space, temporal_eq, h,
    temporal_second, hg, level]
  simp only [gains, id_eq, spatial, temporal, first, db, b, f]
  ring

theorem recursive (p : Point) (u : ℝ) :
    S.hocbfValue b gains 2 p u = S.bookValue b gains 2 p u + 2 * Real.exp p.1 * p.2.2 := by
  have hg : S.timeLieG first p u = Real.exp p.1 * u := input_first p u
  change fderiv ℝ (S.hocbfPsi b gains 1) p (1, f p.2) +
    S.hocbfPsi b gains 1 p + S.timeLieG (S.hocbfPsi b gains 1) p u = _
  rw [level, hg, d_first, d_db, d_b, printed]
  simp only [first, db, b, f]
  ring

theorem margin (t : ℝ) (ht : 0 ≤ t) (z : ℝ × ℝ) :
    3 * t ≤ S.bookValue b gains 2 (t, z) (feedback (t, z)) := by
  rw [printed]
  simp only [feedback]
  nlinarith [Real.add_one_le_exp t]

theorem everywhere (t : ℝ) (ht : 0 ≤ t) (z : ℝ × ℝ) :
    feedback (t, z) ∈ S.bookInputs b gains 2 (t, z) :=
  ⟨admissible, (mul_nonneg (by norm_num) ht).trans (margin t ht z)⟩

theorem all_solutions : S.SatisfiesBookInputsFrom b gains 2 0 feedback :=
  satisfiesBookInputsFrom_of_forall everywhere

theorem book_certificate : S.IsBookHOCBFWith b gains 2 0 := by
  refine isBookHOCBFWith_of_inputs new_chain new_regular ?_
    (fun t ht z _ ↦ ⟨_, everywhere t ht z⟩)
  intro t _ z _
  change S.timeLieG (S.timeLieF b) (t, z) ≠ 0
  rw [space]
  exact input_ne_zero (input_spatial _)

open HOCBFOrbit (orbit τ time_pos time_lt)

theorem initial_levels (c : ℝ) :
    b (0, orbit c 0) = 5 ∧ S.hocbfPsi b gains 1 (0, orbit c 0) = 4 - c := by
  rw [level]
  norm_num [orbit, first, b, db]
  ring

theorem starts {c : ℝ} (hc : c ≤ 4) : orbit c 0 ∈ S.hocbfRegion b gains 2 0 := by
  rw [same_region, mem_iff, ← level, (initial_levels c).1, (initial_levels c).2]
  exact ⟨by norm_num, sub_nonneg.mpr hc⟩

theorem solve (c : ℝ) : IsSolutionFrom (S.closedLoop feedback) (orbit c) 0 := by
  rw [field]
  exact HOCBFOrbit.orbit_solution c

/-- Both the report's boundary start and the strictly interior start exit. -/
theorem exit_family {c : ℝ} (hc : 3 ≤ c) (hc' : c ≤ 4) :
    IsSolutionFrom (S.closedLoop feedback) (orbit c) 0 ∧
    orbit c 0 ∈ S.hocbfRegion b gains 2 0 ∧
    (∀ t ≥ 0, feedback (t, orbit c t) ∈ S.bookInputs b gains 2 (t, orbit c t)) ∧
    b (τ, orbit c τ) < 0 ∧ orbit c τ ∉ S.hocbfRegion b gains 2 τ := by
  have hn := HOCBFOrbit.orbit_negative hc
  refine ⟨solve c, starts hc', all_solutions _ (solve c) (starts hc'), hn, ?_⟩
  rw [same_region, mem_iff]
  exact fun h ↦ hn.not_ge h.1

theorem initial_values (c u : ℝ) :
    S.bookValue b gains 2 (0, orbit c 0) u = u ∧
    S.hocbfValue b gains 2 (0, orbit c 0) u = u - 8 - 2 * c := by
  rw [recursive, printed]
  norm_num [orbit]
  ring

/-- The comparison required by the repaired theorem already fails at t = 0. -/
theorem comparison_fails :
    ¬ (∀ x, IsSolutionFrom (S.closedLoop feedback) x 0 → x 0 ∈ S.hocbfRegion b gains 2 0 →
      ∀ s ≥ 0, S.bookValue b gains 2 (s, x s) (feedback (s, x s)) ≤
        S.hocbfValue b gains 2 (s, x s) (feedback (s, x s))) := by
  intro h
  have hle := h _ (solve 4) (starts le_rfl) 0 le_rfl
  rw [(initial_values 4 _).1, (initial_values 4 _).2] at hle
  norm_num [feedback] at hle

/-- Even the best input in the original box cannot satisfy the recursive
test at the strict start. The gain functions are kept fixed. -/
theorem no_recursive_certificate : ¬ S.IsHOCBFWith b gains 2 0 := by
  intro h
  obtain ⟨u, hu, _⟩ := h.exists_isMaxOn isCompact_Icc le_rfl (starts (c := 3) (by norm_num))
  have hmax : u ≤ 1 := hu.1.2
  have hval := hu.2
  rw [(initial_values 3 u).2] at hval
  linarith

/-- A strictly positive printed value and a negative recursive value at
the same positive time along each escaping orbit. -/
theorem strict_mismatch {c : ℝ} (hc : 3 ≤ c) (hc' : c ≤ 4) :
    ∃ s ∈ Ioc 0 τ, 0 < S.bookValue b gains 2 (s, orbit c s) 0 ∧
      S.hocbfValue b gains 2 (s, orbit c s) 0 < 0 := by
  obtain ⟨hx, ha, _, _, hout⟩ := exit_family hc hc'
  obtain ⟨s, hs, hl, _, hr⟩ := book_certificate.exists_mismatch_of_exit
    (fun _ _ _ hn ↦ hn.le) all_solutions hx ha time_pos.le hout
  have hp : 0 < s := hs.1.lt_of_ne (by
    rintro rfl
    exact hl.not_ge (ha 1 (by decide)))
  exact ⟨s, ⟨hp, hs.2⟩, (mul_pos (by norm_num) hp).trans_le (margin s hp.le _), hr⟩

theorem fails_invariance :
    ¬ IsTimeVaryingInvariantFrom (S.closedLoop feedback) (S.hocbfRegion b gains 2) 0 := by
  obtain ⟨hx, ha, _, _, hout⟩ := exit_family (c := 4) (by norm_num) le_rfl
  exact fun h ↦ hout (h _ hx ha τ time_pos.le)

/-- Counterexample 50. No trajectory is excluded by (3.7), and the
stronger all-solutions reading still does not imply invariance. -/
theorem counterexample :
    S.IsBookHOCBFWith b gains 2 0 ∧ ¬ S.IsHOCBFWith b gains 2 0 ∧
    IsCompact S.inputs ∧ LipschitzWith 0 feedback ∧
    (∀ a, IsForwardCompleteFrom (S.closedLoop feedback) a) ∧
    (∀ t ≥ 0, ∀ z, feedback (t, z) ∈ S.bookInputs b gains 2 (t, z)) ∧
    S.SatisfiesBookInputsFrom b gains 2 0 feedback ∧
    (∃ x, IsSolutionFrom (S.closedLoop feedback) x 0 ∧ x 0 ∈ S.hocbfRegion b gains 2 0 ∧
      0 < b (0, x 0) ∧ 0 < S.hocbfPsi b gains 1 (0, x 0) ∧ b (τ, x τ) < 0) ∧
    ¬ IsTimeVaryingInvariantFrom (S.closedLoop feedback) (S.hocbfRegion b gains 2) 0 := by
  refine ⟨book_certificate, no_recursive_certificate, isCompact_Icc, feedback_lipschitz,
    complete, everywhere, all_solutions, ?_, fails_invariance⟩
  refine ⟨orbit 3, solve 3, starts (by norm_num), ?_, ?_, HOCBFOrbit.strict_negative⟩
  · rw [(initial_levels 3).1]; norm_num
  · rw [(initial_levels 3).2]; norm_num

end
end HOCBFAllSolutions
