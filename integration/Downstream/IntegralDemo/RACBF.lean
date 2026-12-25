module

import ILeanSafeAutonomyCBF

/-! # A downstream RACBF certificate and execution (Section 6.3)

Both scalar integrators have free controls. The gap is x − r and both
gains are the identity. A feedback with finite values can enforce both
inequalities even though the supremum in (6.30) has no maximizer.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.RACBF

namespace IntegralDemo.RelaxationAdaptive

noncomputable section

def S : ControlAffineSystem ℝ ℝ where
  f _ := 0
  g _ := ContinuousLinearMap.id ℝ ℝ
  inputs := univ
  closed_inputs := isClosed_univ
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def D : Data ℝ ℝ := ⟨1, id, id, fun _ ↦ id, fun _ ↦ id⟩

def gap (y : ℝ × ℝ) := y.1 - y.2

theorem degree : S.HasRelativeDegreeOn id univ 1 := by
  apply hasRelativeDegreeOn_one_iff.mpr
  refine ⟨univ_nonempty, fun _ _ ↦ differentiableAt_id, ?_⟩
  intro z _ he
  have h : S.lieG id z 1 = 0 := DFunLike.congr_fun he 1
  simp [lieG, S, fderiv_id] at h

theorem joint_degree : (joint S S).HasRelativeDegreeOn gap univ 1 := by
  apply hasRelativeDegreeOn_one_iff.mpr
  refine ⟨univ_nonempty, fun _ _ ↦ differentiableAt_fst.sub differentiableAt_snd, ?_⟩
  intro z _ he
  have h : (joint S S).lieG gap z (1, 0) = 0 := DFunLike.congr_fun he (1, 0)
  unfold lieG gap at h
  erw [((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).sub hasFDerivAt_snd).fderiv] at h
  change (1 : ℝ) - 0 = 0 at h
  simp at h

private theorem chain_one {E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {P : ControlAffineSystem E U}
    {b : E → ℝ} (hd : P.HasRelativeDegreeOn b univ 1) (hs : ContDiff ℝ 1 b) :
    P.HasHOCBFChain (b ∘ Prod.snd) (fun _ ↦ id) 1 0 := by
  refine ⟨hasTimeRelativeDegreeOn_autonomous_iff.mpr (hd.mono (subset_univ _)
    ((nonempty_Ici.prod univ_nonempty).image _)), fun _ _ _ ↦ (hs.comp contDiff_snd).contDiffAt,
    fun _ _ ↦ Or.inr ⟨⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩,
      strictMono_id.strictMonoOn _, rfl⟩, differentiable_id.differentiableOn⟩, ?_, ?_,
    fun _ _ _ ↦ rfl⟩
  · intro i hi t _ z
    obtain rfl : i = 0 := by omega
    exact ((hs.comp contDiff_snd).differentiable one_ne_zero).differentiableAt
  · intro i hi
    omega

theorem aux_row (t r ν : ℝ) :
    S.hocbfValue (D.r ∘ Prod.snd) D.β D.m (t, r) ν = ν + r := by
  change S.hocbfValue (id ∘ Prod.snd) D.β 1 (t, r) ν = _
  rw [hocbfValue_one_eq_bookValue _ _ (differentiableAt_id.comp _ differentiableAt_snd),
    bookValue_one_autonomous]
  simp [cbfValue, lieF, lieG, fderiv_id, D, S]

theorem row (t : ℝ) (y w : ℝ × ℝ) :
    value S S D t y w = w.1 - w.2 + (y.1 - y.2) := by
  have dg : DifferentiableAt ℝ (gap ∘ Prod.snd) (t, y) :=
    differentiableAt_snd.fst.sub differentiableAt_snd.snd
  change (joint S S).hocbfValue (gap ∘ Prod.snd) D.α 1 (t, y) w = _
  rw [hocbfValue_one_eq_bookValue _ _ dg, bookValue_one_autonomous]
  unfold cbfValue lieF lieG gap
  erw [((hasFDerivAt_fst (𝕜 := ℝ) (p := y)).sub hasFDerivAt_snd).fderiv]
  change 0 + 0 - 0 + (w.1 - w.2) + (y.1 - y.2) = _
  simp

def k (p : ℝ × ℝ × ℝ) := (p.1 + 3 - p.2.1, p.1 + 2 - p.2.2)

theorem lipschitz : ∃ K, LipschitzWith K k := by
  have h : LipschitzWith 1 (@Prod.fst ℝ (ℝ × ℝ)) := LipschitzWith.prod_fst
  have g : LipschitzWith 1 (@Prod.snd ℝ (ℝ × ℝ)) := LipschitzWith.prod_snd
  exact ⟨_, ((h.add (LipschitzWith.const 3)).sub (LipschitzWith.prod_fst.comp g)).prodMk
    ((h.add (LipschitzWith.const 2)).sub (LipschitzWith.prod_snd.comp g))⟩

/-- This finite feedback works on the entire state space for every t ≥ 0. -/
theorem executes (t : ℝ) (ht : 0 ≤ t) (y : ℝ × ℝ) :
    k (t, y) ∈ RACBF.inputs S S D t y := by
  refine ⟨⟨mem_univ _, mem_univ _, ?_⟩, ?_⟩
  · rw [aux_row]
    change 0 ≤ t + 2 - y.2 + y.2
    linarith
  · rw [row]
    unfold k
    dsimp
    linarith

theorem certificate : IsRACBFWith S S D 0 := by
  refine ⟨degree, ?_, chain_one joint_degree (contDiff_fst.sub contDiff_snd), ?_,
    fun t ht y _ ↦ sup_nonneg_of_mem (executes t ht y)⟩
  · apply isHOCBFWith_of_inputs (chain_one degree contDiff_id)
    intro t ht r _
    exact ⟨_, (executes t ht (r, r)).1.2⟩
  · intro i hi
    change i + 1 < 1 at hi
    omega

example : IsRACBF S S id id 1 0 := ⟨D.α, D.β, certificate⟩

/-- Increasing only the physical command keeps the auxiliary constraint
valid and strictly improves the objective of the supremum in (6.30). -/
theorem no_maximizer (t : ℝ) (y w : ℝ × ℝ) (hw : w ∈ decisions S S D t y.2) :
    ¬IsMaxOn (value S S D t y) (decisions S S D t y.2) w := by
  intro h
  have h' := isMaxOn_iff.mp h (w.1 + 1, w.2) ⟨mem_univ _, hw.2⟩
  rw [row, row] at h'
  dsimp at h'
  linarith

def path (t : ℝ) := (t + 2, t + 1)

/-- An allowed pair can fail the gap inequality at a safe initial state. -/
theorem rejected :
    ((0, 2) : ℝ × ℝ) ∈ decisions S S D 0 (path 0).2 ∧
      ((0, 2) : ℝ × ℝ) ∉ RACBF.inputs S S D 0 (path 0) := by
  refine ⟨⟨mem_univ _, mem_univ _, ?_⟩, fun h ↦ ?_⟩
  · rw [aux_row]
    norm_num [path]
  · have hbad := h.2
    rw [row] at hbad
    norm_num [path] at hbad

theorem applied (t : ℝ) : k (t, path t) = (1, 1) := by
  ext <;> simp [k, path] <;> ring

theorem initial : path 0 ∈ safe S S D 0 := by
  constructor <;> intro i hi <;> change i < 1 at hi <;> obtain rfl : i = 0 := by omega
  · change (0 : ℝ) ≤ 0 + 2 - (0 + 1)
    linarith
  · change (0 : ℝ) ≤ 0 + 1
    simp

theorem solution : IsSolution ((joint S S).closedLoop k) path := by
  apply solutionOn_augment_iff.mpr
  constructor
  · intro t _
    change HasDerivWithinAt (fun t : ℝ ↦ t + 2) (0 + ((k (t, path t)).1 + 0)) (Ici 0) t
    rw [applied, add_zero, zero_add]
    exact ((hasDerivAt_id' t).add_const 2).hasDerivWithinAt
  · intro t _
    change HasDerivWithinAt (fun t : ℝ ↦ t + 1) (0 + (k (t, path t)).2) (Ici 0) t
    rw [applied, zero_add]
    exact ((hasDerivAt_id' t).add_const 1).hasDerivWithinAt

theorem signs : Signs D :=
  ⟨fun _ _ _ hx ↦ hx.le, fun _ _ _ hx ↦ hx.le⟩

/-- The statewise feedback is valid on both chains for all joint solutions. -/
theorem invariant :
    IsTimeVaryingInvariantFrom ((joint S S).closedLoop k) (safe S S D) 0 :=
  certificate.forwardInvariant_of_feedback signs executes

/-- Use the same solution for the intermediate levels and physical projection. -/
theorem interval (T : ℝ) :
    (∀ t ∈ Icc (0 : ℝ) T, path t ∈ safe S S D t) ∧
    IsSolutionOn (S.closedLoop (liftedInput (ContinuousLinearMap.id ℝ ℝ) 0 k path))
      (fun t ↦ t + 2) (Icc 0 T) ∧
    ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ t + 1 ∧ t + 1 ≤ t + 2 ∧ 0 ≤ t + 2 := by
  have hx : IsSolutionOn ((joint S S).closedLoop k) path (Icc 0 T) :=
    IsSolutionOn.mono (T := Ici 0) solution Icc_subset_Ici_self
  have hu (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) := executes t ht.1 (path t)
  exact ⟨certificate.mem_on signs hx initial hu, certificate.project_on signs hx initial hu⟩

theorem physical : ∀ t ≥ (0 : ℝ), 0 ≤ t + 2 :=
  certificate.physical (k := k) signs solution initial (fun t ht ↦ executes t ht (path t))

end

end IntegralDemo.RelaxationAdaptive
