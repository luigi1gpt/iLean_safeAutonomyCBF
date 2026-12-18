module

import Examples.DoubleIntegrator
import ILeanSafeAutonomyCBF.Feasibility.SecondOrder
import ILeanSafeAutonomyCBF.HOCBF.InitialGains
import ILeanSafeAutonomyCBF.Synthesis.HighOrderFeasibility
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Remark 4.1 on the double integrator

At (x,v) = (1,−1) each position constraint passes both initial levels
and admits a bounded acceleration. Opposing input directions can still
force disjoint rows. With a common maximizing input, the two individual
margin checks suffice. All feasibility assertions here are pointwise.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem Examples.DoubleIntegrator

namespace HighOrderFamily

noncomputable section

abbrev State := ℝ × ℝ

def S : ControlAffineSystem State ℝ :=
  { integrator with inputs := Icc (-1) 1, closed_inputs := isClosed_Icc }

def start : State := (1, -1)

/-- An affine position constraint with the same positive gain at each level. -/
structure Bound where
  a : ℝ
  c : ℝ
  k : ℝ
  slope : a ≠ 0
  pos : 0 < k

namespace Bound

variable (d : Bound)

def b (z : State) : ℝ := d.a * z.1 + d.c

def α := penaltyGain (fun _ ↦ d.k) (fun _ ↦ id)

theorem drift : S.lieF d.b = fun z ↦ d.a * z.2 := by
  funext z
  rw [lieF]
  unfold b
  erw [((hasFDerivAt_fst.const_mul d.a).add_const d.c).fderiv]
  simp [S, integrator]

theorem degree : S.HasRelativeDegreeOn d.b univ 2 := by
  refine ⟨univ_nonempty, by decide, ?_, ?_, ?_⟩
  · intro i hi z _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact (differentiableAt_fst.const_mul d.a).add_const d.c
    · change DifferentiableAt ℝ (S.lieF d.b) z
      rw [drift]
      exact differentiableAt_snd.const_mul d.a
  · intro i hi z _
    obtain rfl : i = 0 := by omega
    change S.lieG d.b z = 0
    apply ContinuousLinearMap.ext
    intro u
    rw [lieG]
    unfold b
    erw [((hasFDerivAt_fst.const_mul d.a).add_const d.c).fderiv]
    simp [S, integrator]
  · intro z _ h
    have he : S.lieG (S.lieF d.b) z 1 = 0 := DFunLike.congr_fun h 1
    rw [drift, lieG] at he
    erw [(hasFDerivAt_snd.const_mul d.a).fderiv] at he
    exact d.slope (by simpa [S, integrator] using he)

theorem first : S.autonomousPsi d.b d.α 1 = fun z ↦ d.a * z.2 + d.k * d.b z := by
  funext z
  change S.lieF d.b z + d.k * d.b z = _
  rw [drift]

theorem direction (z : State) (u : ℝ) :
    S.lieG (S.autonomousPsi d.b d.α 1) z u = d.a * u := by
  rw [first, lieG]
  unfold b
  have hd := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).const_mul d.a
  erw [(hd.add (((hasFDerivAt_fst.const_mul d.a).add_const d.c).const_mul d.k)).fderiv]
  simp [S, integrator]

theorem chain (t : ℝ) : S.HasHOCBFChain (d.b ∘ Prod.snd) d.α 2 t := by
  refine ⟨?_, fun _ _ _ ↦ ?_, ?_, ?_, ?_, ?_⟩
  · exact hasTimeRelativeDegreeOn_autonomous_iff.mpr (d.degree.mono (subset_univ _)
      ((nonempty_Ici.prod univ_nonempty).image _))
  · exact ((contDiff_const.mul contDiff_snd.fst).add contDiff_const).contDiffAt
  · exact fun _ _ ↦ Or.inr ⟨classKOn_linearGain d.pos _,
      (differentiable_id.const_mul d.k).differentiableOn⟩
  · intro i hi s _ z
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact (differentiableAt_snd.fst.const_mul d.a).add_const d.c
    · rw [hocbfPsi_autonomous, first]
      exact (differentiableAt_snd.snd.const_mul d.a).add
        (((differentiableAt_snd.fst.const_mul d.a).add_const d.c).const_mul d.k)
  · intro i hi s _ z
    obtain rfl : i = 0 := by omega
    exact d.degree.lower 0 (by decide) z (mem_univ _)
  · intro s _ z
    rw [show 2 - 1 = (1 : ℕ) by decide, hocbfPsi_autonomous, iteratedTotalF_autonomous]
    change S.lieG (S.autonomousPsi d.b d.α 1) z = S.lieG (S.lieF d.b) z
    apply ContinuousLinearMap.ext
    intro u
    rw [direction, drift, lieG]
    erw [(hasFDerivAt_snd.const_mul d.a).fderiv]
    simp [S, integrator]

theorem levels (t : ℝ) : start ∈ S.hocbfRegion (d.b ∘ Prod.snd) d.α 2 t ↔
    0 ≤ d.a + d.c ∧ 0 ≤ -d.a + d.k * (d.a + d.c) := by
  rw [α, mem_linear_penalty_region_iff, drift]
  simp [b, start]

theorem row (t u : ℝ) :
    S.hocbfValue (d.b ∘ Prod.snd) d.α 2 (t, start) u =
      d.a * u - 2 * d.k * d.a + d.k ^ 2 * (d.a + d.c) := by
  obtain ⟨h, _⟩ := linear_penalty_values d.degree (mem_univ start) (fun _ ↦ d.k) t u
  rw [α, h, iteratedLieF_succ, iteratedLieF_succ, iteratedLieF_zero, drift, lieF, lieG]
  erw [(hasFDerivAt_snd.const_mul d.a).fderiv]
  simp [S, integrator, start, b]
  ring

end Bound

def lower : Bound := ⟨1, 0, 1, one_ne_zero, one_pos⟩

def upper : Bound := ⟨-1, 2, 1 / 4, by norm_num, by norm_num⟩

def shifted : Bound := ⟨1, 1, 1 / 2, one_ne_zero, by norm_num⟩

def pair (d : Bound) (i : Bool) := if i then d else lower

def rows (d : Bound) (t : ℝ) (i : Bool) : Set ℝ :=
  (S.hocbfRow ((pair d i).b ∘ Prod.snd) (pair d i).α 2 (t, start)).inputs

theorem initial (t : ℝ) (d : Bound) (hd : d = upper ∨ d = shifted) (i : Bool) :
    start ∈ S.hocbfRegion ((pair d i).b ∘ Prod.snd) (pair d i).α 2 t := by
  rw [Bound.levels]
  rcases hd with rfl | rfl <;> cases i <;> norm_num [pair, lower, upper, shifted]

theorem opposing (t u : ℝ) :
    S.hocbfValue (lower.b ∘ Prod.snd) lower.α 2 (t, start) u = u - 1 ∧
    S.hocbfValue (upper.b ∘ Prod.snd) upper.α 2 (t, start) u = -u + 9 / 16 := by
  rw [Bound.row, Bound.row]
  constructor <;> norm_num [lower, upper] <;> ring

/-- The two levels are valid for both constraints, but u ≥ 1 and u ≤ 9/16 conflict. -/
theorem conflict (t : ℝ) :
    (∀ i, start ∈ S.hocbfRegion ((pair upper i).b ∘ Prod.snd) (pair upper i).α 2 t) ∧
    IsIndividuallyFeasible S.inputs (rows upper t) ∧
    ¬ IsJointlyFeasible S.inputs (rows upper t) := by
  refine ⟨initial t upper (Or.inl rfl), ?_, ?_⟩
  · intro i
    cases i
    · refine ⟨1, ⟨by norm_num, le_rfl⟩, mem_hocbfRow_iff.mpr ?_⟩
      exact ((opposing t 1).1.trans (sub_self 1)).ge
    · refine ⟨0, ⟨neg_one_lt_zero.le, zero_le_one⟩, mem_hocbfRow_iff.mpr ?_⟩
      exact (opposing t 0).2.ge.trans' (by norm_num)
  · intro h
    obtain ⟨u, _, hu⟩ := isJointlyFeasible_iff.mp h
    have hl := (mem_hocbfRow_iff.mp (hu false)).trans (opposing t u).1.le
    have hr := (mem_hocbfRow_iff.mp (hu true)).trans (opposing t u).2.le
    linarith

/-- The shifted lower bound gives u ≥ 1/2. Both maxima occur at u = 1. -/
theorem compatible (t : ℝ) :
    (∀ i, start ∈ S.hocbfRegion ((pair shifted i).b ∘ Prod.snd) (pair shifted i).α 2 t) ∧
    IsJointlyFeasible S.inputs (rows shifted t) := by
  have h1 : (1 : ℝ) ∈ S.inputs := ⟨by norm_num, le_rfl⟩
  have hc (i : Bool) : S.IsFeasibilityCorner
      (S.autonomousPsi (pair shifted i).b (pair shifted i).α 1) univ 1 := by
    refine ⟨h1, fun z _ u hu ↦ ?_⟩
    rw [Bound.direction, Bound.direction]
    have ha : (pair shifted i).a = 1 := by cases i <;> rfl
    rw [ha, one_mul, one_mul]
    exact hu.2
  refine ⟨initial t shifted (Or.inr rfl), ?_⟩
  apply (jointlyFeasible_highRows_iff_of_common_corner
    (b := fun i ↦ (pair shifted i).b) (α := fun i ↦ (pair shifted i).α)
    (n := fun _ ↦ 1) h1 hc (mem_univ start) t).mpr
  intro i
  rw [highFeasibilityBarrier, feasibilityBarrier, ← hocbfValue_eq_cbfValue_last _ _ _ _ t,
    Bound.row]
  cases i <;> norm_num [pair, lower, shifted]

/-- With two nonpositive leading components, the relaxed test (4.23)
reduces exactly to (4.24) at the lower corner. -/
example {A : ControlAffineSystem State (EuclideanSpace ℝ (Fin 2))}
    {l h : Fin 2 → ℝ} (ha : A.inputs = (InputBox.euclidean l h).inputs) (hl : l ≤ h)
    {b : State → ℝ} {α : ℕ → ℝ → ℝ} (hc : A.HasHOCBFChain (b ∘ Prod.snd) α 2 0)
    (hg : ∀ z : State, ∀ i, A.lieG (A.lieF b) z (EuclideanSpace.basisFun (Fin 2) ℝ i) ≤ 0)
    (x : State) :
    let row := A.cbfRow (A.autonomousPsi b α 1) (α 1) x
    (row.boxSlab l h ∩ row.inputs).Nonempty ↔
      0 ≤ A.highFeasibilityBarrier b α 1 (WithLp.toLp 2 l) x := by
  have hm := highCorner_of_nonpos (n := 1) (X := univ) ha hl hc (fun z _ ↦ hg z)
  exact (hocbfInputs_nonempty_iff_slab ha hl b α 1 0 x).symm.trans (hm.high_iff (mem_univ x) 0)

/-- An empty family still needs one admissible control. -/
example (t : ℝ) (f : Empty → Bound) :
    IsJointlyFeasible S.inputs
      (fun i ↦ (S.hocbfRow ((f i).b ∘ Prod.snd) (f i).α 2 (t, start)).inputs) := by
  have hz : (0 : ℝ) ∈ S.inputs := ⟨by norm_num, zero_le_one⟩
  exact (jointlyFeasible_highRows_iff_of_common_corner
    (b := fun i ↦ (f i).b) (α := fun i ↦ (f i).α) (n := fun _ ↦ 1) hz
    (fun i ↦ nomatch i) (mem_univ start) t).mpr fun i ↦ nomatch i

end

end HighOrderFamily
