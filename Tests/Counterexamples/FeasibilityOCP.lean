module

import ILeanSafeAutonomyCBF.Learning.Online
import ILeanSafeAutonomyCBF.Learning.CertifiedRegion
import ILeanSafeAutonomyCBF.HOCBF.Book
import ILeanSafeAutonomyCBF.HOCBF.InitialGains
import ILeanSafeAutonomyCBF.OptimalControl.Problem
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 90. Exact classification of an actual OCP in Theorem 5.1

For q' = -q - exp(v), v' = u ∈ [-2,0], the feasibility test for a fresh
unit horizon at any state is exactly q ≥ 0. With gains 2s and s the learned
row forces u = -2. The full initial intersection is q ≥ exp(v).
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.Learning

namespace FeasibilityOCPCounterexample

noncomputable section

abbrev State := ℝ × ℝ

def S : ControlAffineSystem State ℝ where
  f := fun z ↦ (-z.1 - Real.exp z.2, 0)
  g := fun _ ↦ ContinuousLinearMap.inr ℝ ℝ ℝ
  inputs := (InputBox.scalar (-2) 0).inputs
  closed_inputs := (InputBox.scalar (-2) 0).isClosed_inputs
  drift_lip := by
    apply ContDiff.locallyLipschitz (𝕂 := ℝ)
    fun_prop
  gain_lip := (LipschitzWith.const _).locallyLipschitz

theorem dynamics (k : ℝ × State → ℝ) (p : ℝ × State) :
    S.closedLoop k p = (-p.2.1 - Real.exp p.2.2, k p) := by
  simp [S, closedLoop]

theorem inputs (u : ℝ) : u ∈ S.inputs ↔ -2 ≤ u ∧ u ≤ 0 := InputBox.mem_scalar

def c : ℝ := 1 - Real.exp (-1)
def b (z : State) := z.1 + c * Real.exp z.2
def H : State → ℝ := Prod.fst

theorem c_pos : 0 < c := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
theorem c_lt : c < 1 := sub_lt_self _ (Real.exp_pos _)

def P (z : State) : OCP State ℝ Unit where
  sys := S
  box := InputBox.scalar (-2) 0
  inputs_eq := rfl
  T := 1
  T_pos := zero_lt_one
  initial := z
  target := 0
  running := fun r ↦ r ^ 2
  increasing := fun _ ha _ hb hab ↦ (sq_lt_sq₀ ha hb).mpr hab
  weight := 1
  weight_nonneg := zero_le_one
  b := b
  smooth := by unfold b; fun_prop

/-- Terminal safety is necessary. The derivative of this weighted state is
(exp(t) - 1) exp(v) u, hence nonpositive for every admissible input. -/
theorem terminal_bound {z : State} {x : ℝ → State} {u : ℝ → ℝ}
    (h : (P z).Admissible x u) : Real.exp 1 * b (x 1) ≤ H z := by
  let w := fun t ↦ Real.exp t * (x t).1 + (Real.exp t - 1) * Real.exp (x t).2
  let d := fun t ↦ (Real.exp t - 1) * Real.exp (x t).2 * u t
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivWithinAt w (d t) (Icc 0 1) t := by
    have hv := h.solution t ht
    change HasDerivWithinAt x (S.closedLoop (fun p ↦ u p.1) (t, x t)) (Icc 0 1) t at hv
    rw [dynamics] at hv
    have hq : HasDerivWithinAt (fun s ↦ (x s).1) (-(x t).1 - Real.exp (x t).2)
        (Icc 0 1) t := (hasFDerivAt_fst (𝕜 := ℝ) (p := x t)).comp_hasDerivWithinAt t hv
    have ha : HasDerivWithinAt (fun s ↦ (x s).2) (u t) (Icc 0 1) t :=
      (hasFDerivAt_snd (𝕜 := ℝ) (p := x t)).comp_hasDerivWithinAt t hv
    have he := (Real.hasDerivAt_exp t).hasDerivWithinAt (s := Icc 0 1)
    convert (he.mul hq).add ((he.sub_const 1).mul ha.exp) using 1
    dsimp [d]
    ring
  have hw : AntitoneOn w (Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := d) (convex_Icc 0 1)
      (fun t ht ↦ (hd t ht).continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).mono interior_subset) ?_
    intro t ht
    have ht' := interior_subset ht
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp ht'.1)) (Real.exp_pos _).le)
      ((inputs _).mp (h.inputs t ht')).2
  have h0 : w 0 = H z := by
    have he : x 0 = z := h.start
    simp [w, he, H]
  have h1 : w 1 = Real.exp 1 * b (x 1) := by
    have he : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    unfold w b c
    linear_combination Real.exp (x 1).2 * he
  rw [← h0, ← h1]
  exact hw (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one

def coast (z : State) (t : ℝ) : State :=
  ((z.1 + Real.exp z.2) * Real.exp (-t) - Real.exp z.2, z.2)

theorem coast_feasible {z : State} (hz : 0 ≤ H z) :
    (P z).Feasible (coast z) (fun _ ↦ 0) := by
  refine ⟨⟨?_, ?_, fun _ _ ↦ (inputs 0).mpr (by norm_num)⟩, ?_⟩
  · change coast z 0 = z
    simp [coast]
  · intro t _
    change HasDerivWithinAt (coast z) (S.closedLoop (fun _ ↦ 0) (t, coast z t)) (Icc 0 1) t
    rw [dynamics]
    have hd := ((((hasDerivAt_id' t).neg.exp.const_mul
      (z.1 + Real.exp z.2)).sub_const (Real.exp z.2)).prodMk (hasDerivAt_const t z.2))
    convert hd.hasDerivWithinAt using 1
    · rfl
    simp [coast]
  · intro t ht
    change 0 ≤ b (coast z t)
    have hm : Real.exp (-1) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (neg_le_neg ht.2)
    change 0 ≤ z.1 at hz
    simp only [b, coast, c]
    nlinarith [mul_nonneg hz (Real.exp_pos (-t)).le,
      mul_le_mul_of_nonneg_left hm (Real.exp_pos z.2).le]

/-- No restriction to the training set or to initially safe states. -/
theorem exact_ocp (z : State) : (P z).IsFeasible ↔ 0 ≤ H z := by
  constructor
  · rintro ⟨x, u, h⟩
    exact (mul_nonneg (Real.exp_pos 1).le
      (show 0 ≤ b (x 1) from h.safe 1 ⟨zero_le_one, le_rfl⟩)).trans
        (terminal_bound h.toAdmissible)
  · exact fun hz ↦ ⟨_, _, coast_feasible hz⟩

/-! ## The same classifier also describes the one-step label from (5.3). -/

def O : Online Unit State ℝ Unit where
  S := S
  τ := SampledData.Schedule.periodic 0 1 zero_lt_one
  steps := 1
  initial := (1 / 2, 0)
  b := fun _ ↦ b ∘ Prod.snd
  Family := Unit
  kind := id
  order := fun _ ↦ 1
  scale := fun _ _ _ ↦ 1 / c
  exponent := fun _ _ _ ↦ 1
  V := fun z ↦ z.1 ^ 2 + z.2 ^ 2
  rate := 1
  C := fun x ↦ x ^ 2
  weight := 1
  weight_nonneg := zero_le_one

theorem db (z v : State) :
    fderiv ℝ b z v = v.1 + c * (Real.exp z.2 * v.2) := by
  have hd := (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).add
    (hasFDerivAt_snd.exp.const_mul c)
  erw [hd.fderiv]
  simp

theorem valid : O.Valid () :=
  fun _ _ _ ↦ ⟨div_pos zero_lt_one c_pos, le_rfl⟩

theorem degree_b : S.HasRelativeDegreeOn b univ 1 := by
  refine hasRelativeDegreeOn_one_iff.mpr ⟨univ_nonempty, ?_, ?_⟩
  · intro z _
    unfold b
    fun_prop
  · intro z _ h
    have he := DFunLike.congr_fun h 1
    change fderiv ℝ b z (0, 1) = 0 at he
    rw [db] at he
    simp only [mul_one, zero_add] at he
    exact (mul_pos c_pos (Real.exp_pos _)).ne' he

theorem row (t : ℝ) (z : State) (u : ℝ) :
    O.value () () (t, z) u = (1 / c - 1) * H z + c * (Real.exp z.2 * u) := by
  change S.hocbfValue (b ∘ Prod.snd) (O.gain () ()) 1 (t, z) u = _
  rw [hocbfValue, hocbfPsi_autonomous]
  change fderiv ℝ b z (-z.1 - Real.exp z.2, 0) + powerGain (1 / c) 1 (b z) +
    fderiv ℝ b z (0, u) = _
  have hg (r : ℝ) : powerGain (1 / c) 1 r = (1 / c) * r := by
    simp only [powerGain, Real.rpow_one]
    split <;> ring
  rw [db, db, hg]
  simp only [b, H]
  have hc := c_pos.ne'
  field_simp
  ring

theorem exact_qp (t : ℝ) (z : State) :
    (O.problem () (t, z)).IsFeasible ↔ 0 ≤ H z := by
  have hs : 0 < 1 / c - 1 := sub_pos.mpr ((lt_div_iff₀ c_pos).mpr (by simpa using c_lt))
  rw [Online.isFeasible_iff]
  constructor
  · rintro ⟨u, hu, h⟩
    have hr := h ()
    rw [row] at hr
    have he := mul_nonpos_of_nonneg_of_nonpos c_pos.le
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos z.2).le ((inputs u).mp hu).2)
    exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (1 / c - 1) * H z) hs
  · intro h
    refine ⟨0, (inputs 0).mpr (by norm_num), ?_⟩
    rintro ⟨⟩
    rw [row, mul_zero, mul_zero, add_zero]
    exact mul_nonneg hs.le h

theorem optimum_iff (t : ℝ) (z : State) :
    (O.problem () (t, z)).HasOptimum ↔ (P z).IsFeasible := by
  have hc : IsCompact O.S.inputs := by
    have he : O.S.inputs = Icc (-2 : ℝ) 0 := Set.ext inputs
    rw [he]
    exact isCompact_Icc
  rw [exact_ocp, ← exact_qp t, Online.isFeasible_iff]
  exact Online.hasOptimum_iff hc (continuous_id.pow 2)

/-! ## Exact order, gains and the learned input constraint (5.21). -/

def gains (i : ℕ) (r : ℝ) := (if i = 0 then 2 else 1) * r
def first (z : State) := z.1 - Real.exp z.2
def drift (z : State) := -z.1 - Real.exp z.2

theorem lie_H : S.lieF H = drift := by
  funext z
  rw [lieF, H, fderiv_fst]
  rfl

theorem input_H (z : State) : S.lieG H z = 0 := by
  rw [lieG, H, fderiv_fst]
  rfl

theorem d_first (z v : State) : fderiv ℝ first z v = v.1 - Real.exp z.2 * v.2 := by
  erw [((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).sub hasFDerivAt_snd.exp).fderiv]
  simp

theorem d_drift (z v : State) : fderiv ℝ drift z v = -v.1 - Real.exp z.2 * v.2 := by
  erw [((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).neg.sub hasFDerivAt_snd.exp).fderiv]
  simp

theorem diff_iterates (j : ℕ) (hj : j < 2) : Differentiable ℝ (S.iteratedLieF H j) := by
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · exact differentiable_fst
  · change Differentiable ℝ (S.lieF H)
    rw [lie_H]
    exact differentiable_fst.neg.sub differentiable_snd.exp

theorem degree : S.HasRelativeDegreeOn H univ 2 := by
  refine ⟨univ_nonempty, zero_lt_two, fun i hi z _ ↦ diff_iterates i hi z, ?_, ?_⟩
  · intro i hi z _
    obtain rfl : i = 0 := by omega
    exact input_H z
  · intro z _ h
    have he := DFunLike.congr_fun h 1
    change S.lieG (S.lieF H) z 1 = 0 at he
    rw [lie_H] at he
    change fderiv ℝ drift z (0, 1) = 0 at he
    rw [d_drift] at he
    simp at he

theorem first_eq : S.autonomousPsi H gains 1 = first := by
  funext z
  change S.lieF H z + 2 * H z = _
  rw [lie_H]
  unfold drift H first
  ring

theorem input_match (p : ℝ × State) :
    S.timeLieG (S.hocbfPsi (H ∘ Prod.snd) gains (2 - 1)) p =
      S.lieG (S.iteratedLieF H (2 - 1)) p.2 := by
  rw [hocbfPsi_autonomous]
  change S.lieG (S.autonomousPsi H gains 1) p.2 = S.lieG (S.lieF H) p.2
  rw [first_eq, lie_H]
  apply ContinuousLinearMap.ext
  intro u
  change fderiv ℝ first p.2 (0, u) = fderiv ℝ drift p.2 (0, u)
  rw [d_first, d_drift, neg_zero]

theorem recursive_value (p : ℝ × State) (u : ℝ) :
    S.hocbfValue (H ∘ Prod.snd) gains 2 p u = -Real.exp p.2.2 * (u + 2) := by
  rw [hocbfValue, input_match, hocbfPsi_autonomous]
  change S.lieF (S.autonomousPsi H gains 1) p.2 +
    1 * S.autonomousPsi H gains 1 p.2 + S.lieG (S.lieF H) p.2 u = _
  rw [first_eq, lie_H]
  change fderiv ℝ first p.2 (-p.2.1 - Real.exp p.2.2, 0) +
    1 * first p.2 + fderiv ℝ drift p.2 (0, u) = _
  rw [d_first, d_drift]
  unfold first
  ring

theorem gain_terms (i j : ℕ) (hij : i + j + 1 < 2) :
    Differentiable ℝ (S.iteratedLieF (gains i ∘ S.autonomousPsi H gains i) j) := by
  obtain rfl : i = 0 := by omega
  obtain rfl : j = 0 := by omega
  change Differentiable ℝ (fun z : State ↦ 2 * z.1)
  fun_prop

theorem printed_value (p : ℝ × State) (u : ℝ) :
    S.bookValue (H ∘ Prod.snd) gains 2 p u = -Real.exp p.2.2 * (u + 2) := by
  rw [← recursive_value]
  exact (hocbfValue_autonomous_eq_bookValue diff_iterates gain_terms
    (input_match p) zero_lt_two u).symm

theorem inputs_iff (p : ℝ × State) (u : ℝ) :
    u ∈ S.bookInputs (H ∘ Prod.snd) gains 2 p ↔ u = -2 := by
  rw [mem_bookInputs_iff, inputs, printed_value]
  constructor
  · intro h
    have hn := nonpos_of_mul_nonneg_right h.2 (neg_lt_zero.mpr (Real.exp_pos _))
    linarith [h.1.1]
  · rintro rfl
    norm_num

def C : StateClassifier State Unit := ⟨fun _ ↦ H, fun _ ↦ 2, fun _ ↦ gains⟩
def k (_ : ℝ × State) : ℝ := -2
def start : State := (1 / 2, 0)

theorem regular : C.Regular S := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ gain_terms, ?_⟩
  · change S.HasHOCBFChain (H ∘ Prod.snd) gains 2 0
    refine ⟨?_, fun _ _ _ ↦ contDiff_snd.fst.contDiffAt, ?_, ?_, ?_, ?_⟩
    · exact hasTimeRelativeDegreeOn_autonomous_iff.mpr
        (degree.mono (subset_univ _) ⟨0, (0, 0), ⟨le_rfl, mem_univ _⟩, rfl⟩)
    · intro i _
      refine Or.inr ⟨classKOn_linearGain ?_ _, ?_⟩
      · split <;> norm_num
      · unfold gains
        fun_prop
    · intro i hi t _ z
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact differentiable_snd.fst _
      · rw [hocbfPsi_autonomous, first_eq]
        exact (differentiable_snd.fst.sub differentiable_snd.snd.exp) _
    · intro i hi _ _ z
      obtain rfl : i = 0 := by omega
      exact input_H z
    · intro t _ z
      rw [iteratedTotalF_autonomous]
      exact input_match (t, z)
  · intro _ i _ r hr
    change (if i = 0 then 2 else 1) * r ≤ 0
    exact mul_nonpos_of_nonneg_of_nonpos (by split <;> norm_num) hr.le

theorem exact_region : C.Exact (P start).feasibleStarts := by
  apply Set.ext
  intro z
  change (∀ _ : Unit, 0 ≤ H z) ↔ (P z).IsFeasible
  rw [exact_ocp]
  exact ⟨fun h ↦ h (), fun h _ ↦ h⟩

theorem core_iff (z : State) : z ∈ C.core S ↔ Real.exp z.2 ≤ z.1 := by
  constructor
  · intro h
    have hm : 0 ≤ S.autonomousPsi H gains 1 z := (h ()).2 1 (by decide)
    rwa [first_eq, first, sub_nonneg] at hm
  · intro h _
    refine ⟨zero_lt_two, ?_⟩
    intro i hi
    change i < 2 at hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact (Real.exp_pos _).le.trans h
    · change 0 ≤ S.autonomousPsi H gains 1 z
      rw [first_eq, first, sub_nonneg]
      exact h

theorem selected (t : ℝ) (z : State) : k (t, z) ∈ C.jointInputs S z := by
  refine ⟨(inputs _).mpr (by norm_num [k]), fun j ↦ ?_⟩
  rw [C.inputs_eq_bookInputs S j zero_lt_two t]
  exact (inputs_iff (t, z) (-2)).mpr rfl

/-! ## Global dynamics under the unique learned controller. -/

def flow (z : State) (t : ℝ) : State :=
  ((z.1 - Real.exp z.2) * Real.exp (-t) + Real.exp (z.2 - 2 * t), z.2 - 2 * t)

theorem flow_zero (z : State) : flow z 0 = z := by simp [flow]

theorem solution (z : State) : IsSolution (S.closedLoop k) (flow z) := by
  intro t _
  rw [dynamics]
  have hv := ((hasDerivAt_id' t).const_mul 2).const_sub z.2
  have hx := (((hasDerivAt_id' t).neg.exp.const_mul (z.1 - Real.exp z.2)).add hv.exp).prodMk hv
  convert hx.hasDerivWithinAt using 1
  · rfl
  simp [flow, k]
  ring

theorem complete : IsForwardComplete (S.closedLoop k) :=
  fun z ↦ ⟨flow z, solution z, flow_zero z⟩

theorem weighted (z : State) (t : ℝ) :
    Real.exp t * H (flow z t) = z.1 - Real.exp z.2 + Real.exp (z.2 - t) := by
  simp only [H, flow, mul_add, mul_left_comm (Real.exp t) (z.1 - Real.exp z.2)]
  rw [← Real.exp_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [show t + (z.2 - 2 * t) = z.2 - t by ring]

/-- For this example the missing high-order initial test is sharp. -/
theorem sharp (z : State) :
    (∀ t ≥ 0, (P (flow z t)).IsFeasible) ↔ z ∈ C.core S := by
  constructor
  · intro h
    rw [core_iff]
    by_contra! hbad
    have hg := sub_pos.mpr hbad
    let t := Real.exp z.2 / (Real.exp z.2 - z.1)
    have ht : 0 ≤ t := (div_pos (Real.exp_pos _) hg).le
    have he : t < Real.exp t := by linarith [Real.add_one_le_exp t]
    have hs := mul_nonneg (Real.exp_pos t).le ((exact_ocp _).mp (h t ht))
    rw [weighted, Real.exp_sub] at hs
    have he' : Real.exp z.2 / Real.exp t < Real.exp z.2 - z.1 :=
      (div_lt_iff₀ (Real.exp_pos _)).mpr ((div_lt_iff₀' hg).mp he)
    linarith
  · intro h
    exact regular.ocp_restarts (P := P start) (k := k) ((C.exact_iff _).mp exact_region).1
      (solution z) (by rw [flow_zero]; exact h) (fun _ _ ↦ selected _ _)

theorem example_initial :
    0 < H start ∧ start ∉ C.core S ∧ ((1, 0) : State) ∈ C.core S := by
  norm_num [core_iff, start, H]

theorem lost : H (flow start 1) < 0 := by
  apply neg_of_mul_neg_right _ (Real.exp_pos 1).le
  rw [weighted]
  simp only [start, Real.exp_zero, zero_sub, Real.exp_neg]
  have he : (Real.exp 1)⁻¹ < 1 / 2 := by
    rw [← one_div]
    exact one_div_lt_one_div_of_lt zero_lt_two Real.exp_one_gt_two
  linarith

/-- The applied controller even solves the original hard constraints on
the entire first horizon. The restart at the end of that horizon fails. -/
theorem first_horizon : (P start).Feasible (flow start) (fun _ ↦ -2) := by
  refine ⟨⟨flow_zero _, IsSolutionOn.mono (T := Ici 0) (solution start) Icc_subset_Ici_self,
    fun _ _ ↦ (inputs _).mpr (by norm_num)⟩, ?_⟩
  intro t ht
  change 0 ≤ b (flow start t)
  have hhalf : 1 / 2 < c := by
    have he := one_div_lt_one_div_of_lt zero_lt_two Real.exp_one_gt_two
    rw [one_div] at he
    unfold c
    rw [Real.exp_neg]
    linarith
  have he : Real.exp t < 3 :=
    (Real.exp_le_exp.mpr (show t ≤ 1 from ht.2)).trans_lt Real.exp_one_lt_three
  have hmul : Real.exp (-t) = Real.exp t * Real.exp (0 - 2 * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [b, flow, start, Real.exp_zero, hmul]
  have hh : 0 ≤ 1 + c - Real.exp t / 2 := by linarith
  linarith [mul_nonneg hh (Real.exp_pos (0 - 2 * t)).le]

theorem not_invariant :
    ¬ IsFeasibilityForwardInvariant (S.closedLoop k) (P start).feasibleStarts := by
  intro h
  have h0 : flow start 0 ∈ (P start).feasibleStarts := by
    rw [flow_zero]
    exact (exact_ocp start).mpr example_initial.1.le
  exact lost.not_ge ((exact_ocp _).mp (h _ (solution start) h0 1 zero_le_one))

/-- Perfect OCP and (5.3) classification, regularity, global solutions,
and pointwise (5.21) still do not cover all feasible starts in Definition 5.2. -/
theorem counterexample :
    C.Exact (P start).feasibleStarts ∧
    (∀ t z, (O.problem () (t, z)).IsFeasible ↔ 0 ≤ H z) ∧
    C.Regular S ∧ LipschitzWith 0 k ∧ IsForwardComplete (S.closedLoop k) ∧
    (∀ t z, k (t, z) ∈ C.jointInputs S z) ∧
    0 < H start ∧ start ∉ C.core S ∧
    (P start).Feasible (flow start) (fun _ ↦ -2) ∧
    ¬ (P (flow start 1)).IsFeasible ∧
    ¬ IsFeasibilityForwardInvariant (S.closedLoop k) (P start).feasibleStarts :=
  ⟨exact_region, exact_qp, regular, LipschitzWith.const _, complete, selected,
    example_initial.1, example_initial.2.1, first_horizon,
    fun h ↦ lost.not_ge ((exact_ocp _).mp h), not_invariant⟩

end

end FeasibilityOCPCounterexample
