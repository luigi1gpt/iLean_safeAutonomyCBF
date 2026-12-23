module

import ILeanSafeAutonomyCBF.Learning.GlobalRestarts
import ILeanSafeAutonomyCBF.HOCBF.Book
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counterexample 109. A feasible restart need not be a global execution

For x' = (1 + x²)(u - 1), the constant control 1 witnesses every feasible
restart. The admissible feedback 0 has no global solution from any state.
The universal input test of Theorem 5.1 then holds vacuously, even though
the actual solution from zero violates the learned row and leaves the set.
-/

open Set Filter Real SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.Learning
open scoped Topology

namespace FeasibilityEscape

noncomputable section

def S : ControlAffineSystem ℝ ℝ where
  f z := -(1 + z ^ 2)
  g z := (ContinuousLinearMap.id ℝ ℝ).smulRight (1 + z ^ 2)
  inputs := (InputBox.scalar 0 1).inputs
  closed_inputs := (InputBox.scalar 0 1).isClosed_inputs
  drift_lip := by
    have h : ContDiff ℝ 1 (fun z : ℝ ↦ 1 + z ^ 2) := contDiff_const.add (contDiff_id.pow 2)
    exact h.neg.locallyLipschitz
  gain_lip := by
    have h : ContDiff ℝ 1 (fun z : ℝ ↦ 1 + z ^ 2) := contDiff_const.add (contDiff_id.pow 2)
    let L := ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)
    exact (L.contDiff.comp h).locallyLipschitz

theorem dynamics (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    S.closedLoop u p = (1 + p.2 ^ 2) * (u p - 1) := by
  change -(1 + p.2 ^ 2) + u p * (1 + p.2 ^ 2) = _
  ring

def P : OCP ℝ ℝ Unit where
  sys := S
  box := InputBox.scalar 0 1
  inputs_eq := rfl
  T := 1
  T_pos := zero_lt_one
  initial := 0
  target := 0
  running := id
  increasing := strictMono_id.strictMonoOn _
  weight := 1
  weight_nonneg := zero_le_one
  b := id
  smooth := contDiff_id

def C : StateClassifier ℝ Unit := ⟨fun _ ↦ id, fun _ ↦ 1, fun _ _ ↦ id⟩

theorem hold (z : ℝ) : IsSolution (S.closedLoop fun _ ↦ 1) (fun _ ↦ z) := by
  intro t _
  rw [dynamics, sub_self, mul_zero]
  exact (hasDerivAt_const t z).hasDerivWithinAt

theorem plan {z : ℝ} (hz : 0 ≤ z) :
    ({ P with initial := z } : OCP ℝ ℝ Unit).Feasible (fun _ ↦ z) (fun _ ↦ 1) :=
  ⟨⟨rfl, IsSolutionOn.mono (T := Ici 0) (hold z) Icc_subset_Ici_self,
    fun _ _ ↦ InputBox.mem_scalar.mpr ⟨zero_le_one, le_rfl⟩⟩, fun _ _ ↦ hz⟩

theorem feasible_iff {z : ℝ} : z ∈ P.feasibleStarts ↔ 0 ≤ z :=
  ⟨fun h ↦ OCP.IsFeasible.initial_safe (P := { P with initial := z }) h,
    fun hz ↦ ⟨_, _, plan hz⟩⟩

theorem exact_region : C.Exact P.feasibleStarts :=
  Set.ext fun _ ↦ ⟨fun hz ↦ feasible_iff.mpr (hz ()), fun hz _ ↦ feasible_iff.mp hz⟩

theorem degree : S.HasRelativeDegreeOn id univ 1 := by
  refine ⟨univ_nonempty, Nat.one_pos, ?_, ?_, ?_⟩
  · intro i hi z _
    obtain rfl : i = 0 := by omega
    exact differentiableAt_id
  · intro i hi
    omega
  · intro z _ he
    have hh : S.lieG id z 1 = 0 := DFunLike.congr_fun he 1
    have hp : 0 < 1 + z ^ 2 := add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)
    exact hp.ne' (by simpa [lieG, S, fderiv_id] using hh)

theorem regular : C.Regular S := by
  refine ⟨fun _ ↦ ?_, ?_, fun _ _ _ _ h ↦ h.le⟩
  · change S.HasHOCBFChain (id ∘ Prod.snd) (fun _ ↦ id) 1 0
    refine ⟨?_, fun _ _ _ ↦ contDiff_snd.contDiffAt, ?_, ?_, ?_, fun _ _ _ ↦ rfl⟩
    · apply hasTimeRelativeDegreeOn_autonomous_iff.mpr
      exact ⟨(nonempty_Ici.prod univ_nonempty).image _, Nat.one_pos,
        fun i hi z _ ↦ degree.smooth i hi z (mem_univ _),
        fun i hi ↦ by omega, fun z _ ↦ degree.leading z (mem_univ _)⟩
    · exact fun _ _ ↦ Or.inr ⟨⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩,
        strictMono_id.strictMonoOn _, rfl⟩, differentiable_id.differentiableOn⟩
    · intro i hi t _ z
      obtain rfl : i = 0 := by omega
      exact differentiableAt_snd
    · intro i hi
      omega
  · intro j i l h
    change i + l + 1 < 1 at h
    omega

def k (_ : ℝ × ℝ) : ℝ := 0

theorem closed (p : ℝ × ℝ) : S.closedLoop k p = -(1 + p.2 ^ 2) := by
  simp [dynamics, k]

/-- Although 0 is a valid physical input, it violates (5.21) at every state. -/
theorem rejected (z : ℝ) : 0 ∉ C.jointInputs S z := by
  intro h
  have hu := h.2 ()
  rw [C.inputs_eq_bookInputs S () Nat.one_pos 0] at hu
  have hh : 0 ≤ S.bookValue (id ∘ Prod.snd) (fun _ ↦ id) 1 (0, z) 0 := hu.2
  rw [bookValue_one_autonomous] at hh
  simp [cbfValue, lieF, lieG, S, fderiv_id] at hh
  nlinarith [sq_nonneg (z - 1 / 2)]

/-- The first pole is an upper bound for every solution with this start. -/
theorem angle {d : ℝ} (hd : 0 ≤ d) {x : ℝ → ℝ}
    (hx : IsSolutionOn (S.closedLoop k) x (Icc 0 d)) :
    arctan (x d) = arctan (x 0) - d := by
  rcases hd.eq_or_lt with rfl | hlt
  · simp
  have h (t : ℝ) (ht : t ∈ Icc 0 d) :
      HasDerivWithinAt (fun s ↦ arctan (x s)) (-1) (Icc 0 d) t := by
    have hs := hx t ht
    rw [closed] at hs
    have hp : 0 < 1 + (x t) ^ 2 := add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)
    simpa only [one_div, mul_neg, inv_mul_cancel₀ hp.ne'] using hs.arctan
  obtain ⟨_, _, hs⟩ := exists_hasDerivAt_eq_slope (fun s ↦ arctan (x s)) (fun _ ↦ -1)
    hlt (fun t ht ↦ (h t ht).continuousWithinAt)
    (fun t ht ↦ (h t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  linarith [(div_eq_iff (sub_pos.mpr hlt).ne').mp hs.symm]

def path (z t : ℝ) := -tan (t - arctan z)

theorem initial (z : ℝ) : path z 0 = z := by simp [path]

theorem local_solution (z : ℝ) :
    IsSolutionOn (S.closedLoop k) (path z) (Ico 0 (arctan z + π / 2)) := by
  intro t ht
  rw [closed]
  have hcos : cos (t - arctan z) ≠ 0 := by
    apply (cos_pos_of_mem_Ioo _).ne'
    exact ⟨by linarith [ht.1, arctan_lt_pi_div_two z], by linarith [ht.2]⟩
  have dtan := hasDerivAt_tan hcos
  rw [one_div, ← inv_one_add_tan_sq hcos, inv_inv] at dtan
  rw [show path z = -(tan ∘ fun s ↦ s - arctan z) by funext s; rfl]
  simpa only [Function.comp_apply, Pi.neg_apply, neg_sq, mul_one] using
    (dtan.comp t ((hasDerivAt_id' t).sub_const (arctan z))).neg.hasDerivWithinAt
      (s := Ico 0 (arctan z + π / 2))

theorem segment_iff {d : ℝ} (hd : 0 ≤ d) (z : ℝ) :
    (∃ x, IsSolutionOn (S.closedLoop k) x (Icc 0 d) ∧ x 0 = z) ↔
      d < arctan z + π / 2 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    linarith [angle hd hx, neg_pi_div_two_lt_arctan (x d)]
  · intro h
    exact ⟨path z, (local_solution z).mono (fun _ ht ↦ ⟨ht.1, ht.2.trans_lt h⟩), initial z⟩

theorem no_global (x : ℝ → ℝ) : ¬ IsSolution (S.closedLoop k) x := by
  intro hx
  let d := arctan (x 0) + π / 2
  have hd : 0 ≤ d := by dsimp [d]; linarith [neg_pi_div_two_lt_arctan (x 0)]
  have h := (segment_iff hd (x 0)).mp
    ⟨x, IsSolutionOn.mono (T := Ici 0) hx Icc_subset_Ici_self, rfl⟩
  exact (lt_irrefl d) h

theorem leaves {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (π / 2)) :
    path 0 t < 0 ∧ path 0 t ∉ P.feasibleStarts := by
  have h : path 0 t < 0 := by
    simpa [path] using neg_lt_zero.mpr (tan_pos_of_pos_of_lt_pi_div_two ht.1 ht.2)
  exact ⟨h, fun hf ↦ h.not_ge (feasible_iff.mp hf)⟩

theorem escape : Tendsto (path 0) (𝓝[<] (π / 2)) atBot := by
  rw [show path 0 = Neg.neg ∘ tan by funext t; simp [path]]
  exact tendsto_neg_atTop_atBot.comp tendsto_tan_pi_div_two

theorem all_global_rows :
    ∀ x, IsSolution (S.closedLoop k) x → x 0 ∈ P.feasibleStarts →
      ∀ t ≥ 0, k (t, x t) ∈ C.jointInputs S (x t) :=
  fun x hx ↦ (no_global x hx).elim

theorem vacuous : IsFeasibilityForwardInvariant (S.closedLoop k) P.feasibleStarts := by
  refine regular.forwardInvariant_of_exact exact_region ?_ all_global_rows
  intro z hz j i hi hi'
  change i < 1 at hi'
  omega

/-- 109. The premise on all global solutions is compatible with a nonempty,
exactly classified domain and no global execution, even from zero. The
displayed local solution leaves the domain and violates the learned row. -/
theorem counterexample :
    S.HasRelativeDegreeOn id univ 1 ∧ C.Regular S ∧ C.Exact P.feasibleStarts ∧
    (0 : ℝ) ∈ P.feasibleStarts ∧ (∀ p, k p ∈ S.inputs) ∧
    (∀ x, IsSolution (S.closedLoop k) x → x 0 ∈ P.feasibleStarts →
      ∀ t ≥ 0, k (t, x t) ∈ C.jointInputs S (x t)) ∧
    IsFeasibilityForwardInvariant (S.closedLoop k) P.feasibleStarts ∧
    (¬ ∃ x, IsSolution (S.closedLoop k) x) ∧
    path 0 0 = 0 ∧ IsSolutionOn (S.closedLoop k) (path 0) (Ico 0 (π / 2)) ∧
    (∀ t ∈ Ioo (0 : ℝ) (π / 2), path 0 t ∉ P.feasibleStarts) ∧
    (∀ t, k (t, path 0 t) ∉ C.jointInputs S (path 0 t)) ∧
    Tendsto (path 0) (𝓝[<] (π / 2)) atBot :=
  ⟨degree, regular, exact_region, feasible_iff.mpr le_rfl,
    fun _ ↦ InputBox.mem_scalar.mpr ⟨le_rfl, zero_le_one⟩, all_global_rows, vacuous,
    fun ⟨x, hx⟩ ↦ no_global x hx, initial 0, by simpa using local_solution 0,
    fun _ ht ↦ (leaves ht).2, fun _ ↦ rejected _, escape⟩

/-- The equivalence for actual restarts detects the missing initial-state witness. -/
theorem not_executable :
    ¬ (∀ z ∈ P.feasibleStarts, ∃ x, IsSolution (S.closedLoop k) x ∧ x 0 = z ∧
      ∀ t ≥ 0, ∃ y u, ({ P with initial := x t } : OCP ℝ ℝ Unit).Feasible y u) := by
  intro run
  obtain ⟨x, hx, _⟩ := (P.exists_restarts_iff k vacuous).mp run 0 (feasible_iff.mpr le_rfl)
  exact no_global x hx

/-- Keeping the plant and plan fixed, change only the actual feedback.
With u = 1 the learned row reduces to z, so each unit segment can be
certified without invoking invariance or assuming the next restart. -/
theorem repaired {z : ℝ} (hz : z ∈ P.feasibleStarts) :
    ∃ x, IsSolution (S.closedLoop fun _ ↦ 1) x ∧ x 0 = z ∧
      ∀ t ≥ 0, x t ∈ C.core S ∧ 1 ∈ C.jointInputs S (x t) ∧
        ∃ y u, ({ P with initial := x t } : OCP ℝ ℝ Unit).Feasible y u := by
  have he : C.core S = P.feasibleStarts :=
    (C.core_eq_of_order_one S (fun _ ↦ rfl)).trans exact_region
  refine regular.exists_restarts_of_uniform_step (P := P) (k := fun _ ↦ 1)
    ((C.exact_iff _).mp exact_region).1 zero_lt_one ?_ (he.symm ▸ hz)
  intro a ha w hw
  have h0 : 0 ≤ w := C.core_subset S hw ()
  have hm : (1 : ℝ) ∈ S.inputs := InputBox.mem_scalar.mpr ⟨zero_le_one, le_rfl⟩
  refine ⟨fun _ ↦ w, IsSolutionOn.mono (T := Ici 0) (hold w) (fun _ ht ↦ ha.trans ht.1),
    rfl, fun _ _ ↦ ⟨hm, ?_⟩⟩
  intro j
  change 1 ∈ C.inputs S j w
  rw [C.inputs_eq_bookInputs S j Nat.one_pos 0]
  refine ⟨hm, ?_⟩
  change 0 ≤ S.bookValue (id ∘ Prod.snd) (fun _ ↦ id) 1 (0, w) 1
  rw [bookValue_one_autonomous]
  simpa [cbfValue, lieF, lieG, S, fderiv_id] using h0

end
end FeasibilityEscape
