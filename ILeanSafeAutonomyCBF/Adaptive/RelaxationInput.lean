module

public import ILeanSafeAutonomyCBF.Adaptive.RACBF
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-! # Eliminating the auxiliary input in Remark 6.4

For a fixed state the two highest-order input coefficients in the
auxiliary channel are opposites. With unrestricted auxiliary actuation
the best auxiliary choice for a given physical control saturates (6.27).
This is a pointwise statement with no assertion about a next sample.
-/

@[expose] public noncomputable section

open Set SafeAutonomyCBF.ControlAffineSystem

namespace SafeAutonomyCBF.RACBF

variable {E U Z V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {S : ControlAffineSystem E U} {A : ControlAffineSystem Z V} {D : Data E Z}
  {a t : ℝ}

private theorem aux_smooth (h : IsRACBFWith S A D a) {i : ℕ} (hi : i < D.m) (z : Z) :
    DifferentiableAt ℝ (A.iteratedLieF D.r i) z :=
  (hasTimeRelativeDegreeOn_autonomous_iff.mp h.aux.chain.degree).smooth i hi z
    ⟨(a, z), ⟨le_rfl, mem_univ _⟩, rfl⟩

private theorem diff_pair {b : E → ℝ} {r : Z → ℝ} (y : E × Z)
    (hb : DifferentiableAt ℝ b y.1) (hr : DifferentiableAt ℝ r y.2) (v : E × Z) :
    fderiv ℝ (fun x : E × Z ↦ b x.1 - r x.2) y v =
    fderiv ℝ b y.1 v.1 - fderiv ℝ r y.2 v.2 := by
  have hd := (hb.hasFDerivAt.comp y (hasFDerivAt_fst (𝕜 := ℝ) (p := y))).sub
    (hr.hasFDerivAt.comp y (hasFDerivAt_snd (𝕜 := ℝ) (p := y)))
  exact DFunLike.congr_fun hd.fderiv v

/-- Separation of the ungained drift iterates of the margin in (6.26). -/
theorem IsRACBFWith.iterated_margin (h : IsRACBFWith S A D a) {i : ℕ} (hi : i ≤ D.m) :
    (joint S A).iteratedLieF (fun y ↦ D.b y.1 - D.r y.2) i =
      fun y ↦ S.iteratedLieF D.b i y.1 - A.iteratedLieF D.r i y.2 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    funext y
    rw [iteratedLieF_succ, ih (by omega), lieF,
      diff_pair y (h.degree.smooth _ hi _ (mem_univ _)) (aux_smooth h hi _)]
    simp only [joint, augment, zero_apply, map_zero, add_zero]
    rfl

/-- The auxiliary coefficient in (6.30) has the opposite sign to that
in (6.27), irrespective of the gains. -/
theorem IsRACBFWith.split_row (h : IsRACBFWith S A D a) (ht : a ≤ t)
    (y : E × Z) (u : U) (ν : V) :
    (joint S A).timeLieG (psi S A D (D.m - 1)) (t, y) (u, ν) =
      S.lieG (S.iteratedLieF D.b (D.m - 1)) y.1 u -
      A.timeLieG (A.hocbfPsi (D.r ∘ Prod.snd) D.β (D.m - 1)) (t, y.2) ν := by
  have hm : D.m - 1 < D.m := Nat.sub_lt h.degree.pos Nat.one_pos
  rw [psi, h.main.last t ht, h.aux.chain.last t ht]
  change (joint S A).timeLieG ((joint S A).iteratedTotalF
    ((fun x : E × Z ↦ D.b x.1 - D.r x.2) ∘ Prod.snd) (D.m - 1)) (t, y) (u, ν) = _
  rw [iteratedTotalF_autonomous, iteratedTotalF_autonomous, h.iterated_margin hm.le]
  exact diff_pair y (h.degree.smooth _ hm _ (mem_univ _)) (aux_smooth h hm _)
    (S.g y.1 u, A.g y.2 ν)

/-- (6.27) plus (6.30) at ν = 0. Zero need not be an admissible command. -/
def combined (S : ControlAffineSystem E U) (A : ControlAffineSystem Z V) (D : Data E Z)
    (t : ℝ) (y : E × Z) (u : U) : ℝ :=
  value S A D t y (u, 0) + A.hocbfValue (D.r ∘ Prod.snd) D.β D.m (t, y.2) 0

theorem IsRACBFWith.add_rows (h : IsRACBFWith S A D a) (ht : a ≤ t)
    (y : E × Z) (u : U) (ν : V) :
    value S A D t y (u, ν) + A.hocbfValue (D.r ∘ Prod.snd) D.β D.m (t, y.2) ν =
      combined S A D t y u := by
  have h₁ := h.split_row ht y u ν
  have h₀ := h.split_row ht y u 0
  unfold psi at h₁ h₀
  unfold combined value hocbfValue
  linarith

/-- The same auxiliary decision must spend between zero and the total
available residual. Valid also when the auxiliary input is constrained. -/
theorem IsRACBFWith.inputs_iff (h : IsRACBFWith S A D a) (ht : a ≤ t)
    (y : E × Z) (u : U) (ν : V) :
    (u, ν) ∈ inputs S A D t y ↔ u ∈ S.inputs ∧ ν ∈ A.inputs ∧
      A.hocbfValue (D.r ∘ Prod.snd) D.β D.m (t, y.2) ν ∈ Icc 0 (combined S A D t y u) := by
  rw [← h.add_rows ht y u ν, mem_Icc, le_add_iff_nonneg_left]
  exact ⟨fun hw ↦ ⟨hw.1.1, hw.1.2.1, hw.1.2.2, hw.2⟩,
    fun hw ↦ ⟨⟨hw.1, hw.2.1, hw.2.2.1⟩, hw.2.2.2⟩⟩

/-- With no auxiliary hard bounds the nonzero auxiliary row can always hit zero. -/
theorem IsRACBFWith.aux_zero (h : IsRACBFWith S A D a) (ht : a ≤ t) (z : Z) :
    ∃ ν, A.hocbfValue (D.r ∘ Prod.snd) D.β D.m (t, z) ν = 0 := by
  let L := A.timeLieG (A.hocbfPsi (D.r ∘ Prod.snd) D.β (D.m - 1)) (t, z)
  let c := A.hocbfPsi (D.r ∘ Prod.snd) D.β D.m (t, z)
  have hn : L ≠ 0 := h.aux.chain.last_ne_zero ht z
  obtain ⟨v, hv⟩ := not_forall.mp (fun he ↦ hn (ContinuousLinearMap.ext he))
  change L v ≠ 0 at hv
  refine ⟨(-c / L v) • v, ?_⟩
  change c + L _ = 0
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv, add_neg_cancel]

/-- Exact projection to the physical input for (6.25) with free actuation. -/
theorem IsRACBFWith.exists_aux_iff (h : IsRACBFWith S A D a) (ht : a ≤ t)
    (hfree : A.inputs = univ) (y : E × Z) (u : U) :
    (∃ ν, (u, ν) ∈ inputs S A D t y) ↔ u ∈ S.inputs ∧ 0 ≤ combined S A D t y u := by
  constructor
  · rintro ⟨ν, hv⟩
    obtain ⟨hu, _, hl, hh⟩ := (h.inputs_iff ht y u ν).mp hv
    exact ⟨hu, hl.trans hh⟩
  · rintro ⟨hu, hc⟩
    obtain ⟨ν, he⟩ := h.aux_zero ht y.2
    exact ⟨ν, (h.inputs_iff ht y u ν).mpr
      ⟨hu, hfree.symm ▸ mem_univ _, he.ge, he.le.trans hc⟩⟩

/-- Compactness of U alone suffices when the auxiliary control is free.
The linear auxiliary row can be saturated simultaneously for all u. -/
theorem IsRACBFWith.exists_isMaxOn_free (h : IsRACBFWith S A D a)
    {y : E × Z} (ht : a ≤ t) (hy : y ∈ region S A D t) (hc : IsCompact S.inputs)
    (hfree : A.inputs = univ) :
    ∃ w ∈ inputs S A D t y, IsMaxOn (value S A D t y) (decisions S A D t y.2) w ∧
      A.hocbfValue (D.r ∘ Prod.snd) D.β D.m (t, y.2) w.2 = 0 := by
  have hs := h.sup_nonneg t ht y hy
  obtain ⟨w, _⟩ := lt_iSup_iff.mp (EReal.bot_lt_zero.trans_le hs)
  obtain ⟨ν, he⟩ := h.aux_zero ht y.2
  have hcont : Continuous (value S A D t y) :=
    continuous_const.add ((joint S A).timeLieG _ _).continuous
  have hf : Continuous (fun u ↦ value S A D t y (u, ν)) :=
    hcont.comp (continuous_id.prodMk continuous_const)
  obtain ⟨u, hu, hmax⟩ := hc.exists_isMaxOn ⟨w.val.1, w.property.1⟩ hf.continuousOn
  have hm : IsMaxOn (value S A D t y) (decisions S A D t y.2) (u, ν) := by
    apply isMaxOn_iff.mpr
    rintro ⟨v, μ⟩ hv
    have hl : 0 ≤ A.hocbfValue (D.r ∘ Prod.snd) D.β D.m (t, y.2) μ := hv.2.2
    have hvu : value S A D t y (v, ν) ≤ value S A D t y (u, ν) :=
      isMaxOn_iff.mp hmax v hv.1
    linarith [h.add_rows ht y v ν, h.add_rows ht y v μ]
  refine ⟨(u, ν), ⟨⟨hu, hfree.symm ▸ mem_univ _, he.ge⟩, ?_⟩, hm, he⟩
  exact EReal.coe_nonneg.mp (hs.trans (iSup_le fun v : decisions S A D t y.2 ↦
    EReal.coe_le_coe_iff.mpr (isMaxOn_iff.mp hm v v.property)))

end SafeAutonomyCBF.RACBF
