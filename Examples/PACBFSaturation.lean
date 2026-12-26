module

public import ILeanSafeAutonomyCBF.Synthesis.AdaptiveFeasibility
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A permanently saturated minimizer for Remark 6.3

Counterexample 135 keeps the first frozen problem of counterexample 123
but changes the second coordinate to y′ = 5u − 1. This allows the larger
target to be uniquely optimal at the lower bound on the entire ray.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.PACBF

namespace PACBFSaturation

@[expose] public noncomputable section

abbrev EmptyBlock := Fin 0 → ℝ
abbrev State := (ℝ × ℝ) × EmptyBlock
abbrev Cmd := Choice (ℝ × EmptyBlock) 0

/-- The static system is unrestricted. The extra box is imposed by (6.17). -/
def S : ControlAffineSystem (ℝ × ℝ) ℝ where
  f z := (-1 - 2 * z.2, -1)
  g _ := (ContinuousLinearMap.id ℝ ℝ).prod ((5 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
  inputs := univ
  closed_inputs := isClosed_univ
  drift_lip := by
    apply ContDiff.locallyLipschitz (𝕂 := ℝ)
    fun_prop
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def A : ControlAffineSystem EmptyBlock EmptyBlock where
  f _ := 0
  g _ := 0
  inputs := univ
  closed_inputs := isClosed_univ
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def D : Data (ℝ × ℝ) EmptyBlock where
  m := 1
  b := Prod.fst
  p _ _ := 0
  α _ := id
  β _ _ := id

theorem row (z : State) (r : ℝ) (w : ℝ × EmptyBlock) :
    value S A D z r w = -1 - 2 * z.1.2 + w.1 + r * z.1.1 := by
  let b : State → ℝ := fun y ↦ y.1.1
  change (joint S A).lieF b z + (joint S A).lieG b z w + r * z.1.1 = _
  rw [lieF, lieG]
  unfold b
  erw [(hasFDerivAt_fst (𝕜 := ℝ) (p := z)).fst.fderiv]
  simp [joint, augment, S]

theorem allowed (t : ℝ) (p : EmptyBlock) (w : ℝ × EmptyBlock) :
    w ∈ decisions S A D t p := by
  exact ⟨mem_univ _, mem_univ _, fun i h ↦ by change i + 1 < 1 at h; omega⟩

theorem certificate : IsPACBFWith S A D (value S A D) 0 := by
  refine ⟨?_, ?_, fun _ _ ↦ ?_, fun _ _ ↦ contDiffOn_id, ?_⟩
  · apply hasRelativeDegreeOn_one_iff.mpr
    refine ⟨univ_nonempty, fun _ _ ↦ differentiableAt_fst, ?_⟩
    intro z _ h
    have hz := DFunLike.congr_fun h 1
    simp [lieG, D, S, fderiv_fst] at hz
  · intro i h
    change i + 1 < 1 at h
    omega
  · exact ⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩, strictMono_id.strictMonoOn _, rfl⟩
  · intro t _ z hz r hr
    have hx : 0 ≤ z.1.1 := hz 0 (by decide)
    apply sup_nonneg_of_mem (w := (1 + 2 * z.1.2, 0))
    refine ⟨allowed _ _ _, ?_⟩
    rw [row]
    dsimp only
    linarith [mul_nonneg hr hx]

theorem printed_certificate : IsBookPACBFWith S A D 0 0 := by
  have he : printed S A D 0 = value S A D := by
    funext z r w
    rw [row]
    simp [printed, D, leadingDrift, leadingInput, iteratedLieF, lieF, lieG, fderiv_fst,
      S, psi]
  rw [IsBookPACBFWith, he]
  exact certificate

def bounds : TimedBox ℝ Unit where
  coord _ := ContinuousLinearMap.id ℝ ℝ
  lower _ _ := 0
  upper _ _ := 1
  lower_lip _ := ⟨_, LipschitzWith.const _⟩
  upper_lip _ := ⟨_, LipschitzWith.const _⟩

def obj (q : ℝ) : Objective 0 :=
  ⟨fun s ↦ s ^ 2, q, 1 / 2, 1, 1, 1 / 2, 1, 1, 1, 1⟩

theorem valid {q : ℝ} (hq : 0 < q) : (obj q).Valid := by
  refine ⟨?_, hq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y _ h
    exact pow_lt_pow_left₀ h hx (by decide : 2 ≠ 0)
  all_goals norm_num [obj]

theorem scale (q : ℝ) : (obj q).CorrectScale (Icc (0 : ℝ) 1) := by
  apply IsGreatest.isLUB
  refine ⟨⟨1, right_mem_Icc.mpr zero_le_one, by norm_num [obj]⟩, ?_⟩
  rintro _ ⟨u, ⟨hl, hu⟩, rfl⟩
  simp only [obj, Real.norm_eq_abs, sq_abs]
  nlinarith

def design (q : ℝ) : Design (ℝ × ℝ) EmptyBlock ℝ Unit D where
  order := by decide
  plant := S
  aux := A
  bounds := bounds
  error _ _ := 0
  rate _ := 1
  rate_pos _ := zero_lt_one
  objective := obj q

abbrev point (q t : ℝ) (z : State) := (design q).point t z

theorem cost (q t : ℝ) (z : State) (w : Cmd) :
    (point q t z).cost w = (w.1.1 ^ 2 + (w.2.1 - q) ^ 2) / 2 := by
  change (obj q).normalized w.1.1 w.1.2 w.2.2 w.2.1 = _
  simp [obj, Objective.normalized, Real.norm_eq_abs]
  ring

theorem residual (q t : ℝ) (z : State) (w : Cmd) :
    (point q t z).offset w.1 + w.2.1 * (point q t z).slope =
      -1 - 2 * z.1.2 + w.1.1 + w.2.1 * z.1.1 := by
  change value S A D z 0 w.1 + w.2.1 * z.1.1 = _
  rw [row, zero_mul, add_zero]

theorem feasible (q t : ℝ) (z : State) (w : Cmd) :
    (point q t z).Feasible w ↔ w.1.1 ∈ Icc 0 1 ∧ 0 ≤ w.2.1 ∧
      0 ≤ -1 - 2 * z.1.2 + w.1.1 + w.2.1 * z.1.1 := by
  unfold Program.Feasible
  erw [residual q t z w]
  constructor
  · rintro ⟨h, hr, hm, _⟩
    exact ⟨h.2 (), hr, hm⟩
  · rintro ⟨hu, hr, hm⟩
    exact ⟨⟨allowed _ _ _, fun _ ↦ hu⟩, hr, hm, fun i ↦ Fin.elim0 i⟩

def start : State := ((1, 0), 0)

def cmd (u r : ℝ) : Cmd := ((u, 0), r, 0)

def target (a : ℝ) := 1 - 2 * a

def winner (a : ℝ) := cmd a (1 - a)

theorem active {a : ℝ} (ha : a ∈ Ico (0 : ℝ) (1 / 2)) :
    (point (target a) 0 start).Active 0 (winner a) := by
  obtain ⟨h, h'⟩ := ha
  refine ⟨(feasible _ _ _ _).mpr ?_, ?_, fun i ↦ Fin.elim0 i⟩
  · simp only [start, winner, cmd, mem_Icc]
    exact ⟨⟨h, by linarith⟩, by linarith, by linarith⟩
  · rw [residual]
    simp only [start, winner, cmd]
    ring

theorem gap_lower {a : ℝ} (ha : a ∈ Ico (0 : ℝ) (1 / 2))
    (w : Cmd) (hw : (point (target a) 0 start).Feasible w) :
    ((w.1.1 - a) ^ 2 + (w.2.1 - (1 - a)) ^ 2) / 2 ≤
      (point (target a) 0 start).cost w - (point (target a) 0 start).cost (winner a) := by
  have h := ((feasible _ _ _ _).mp hw).2.2
  simp only [start] at h
  rw [cost, cost]
  simp only [target, winner, cmd]
  have hl : 0 ≤ w.1.1 + w.2.1 - 1 := by linarith
  linarith [mul_nonneg ha.1 hl]

theorem optimal {a : ℝ} (ha : a ∈ Ico (0 : ℝ) (1 / 2)) :
    (point (target a) 0 start).IsOptimal (winner a) := by
  refine ⟨(active ha).1, fun w hw ↦ sub_nonneg.mp ?_⟩
  exact le_trans (by positivity) (gap_lower ha w hw)

theorem unique {a : ℝ} (ha : a ∈ Ico (0 : ℝ) (1 / 2))
    (w : Cmd) (hw : (point (target a) 0 start).IsOptimal w) : w = winner a := by
  have h := (gap_lower ha w hw.1).trans (sub_nonpos.mpr (hw.2 _ (active ha).1))
  have hu := sq_nonneg (w.1.1 - a)
  have hr := sq_nonneg (w.2.1 - (1 - a))
  refine Prod.ext (Prod.ext ?_ (Subsingleton.elim _ _))
    (Prod.ext ?_ (Subsingleton.elim _ _))
  · change w.1.1 = a
    apply sub_eq_zero.mp
    exact sq_eq_zero_iff.mp (by linarith)
  · change w.2.1 = 1 - a
    apply sub_eq_zero.mp
    exact sq_eq_zero_iff.mp (by linarith)

def path (u t : ℝ) : State :=
  ((1 + (u - 1) * t - (5 * u - 1) * t ^ 2, (5 * u - 1) * t), 0)

theorem path_zero (u : ℝ) : path u 0 = start := by
  simp [path, start]

theorem solution (u : ℝ) :
    IsSolutionFrom ((joint S A).closedLoop (fun _ ↦ (cmd u (1 - u)).1)) (path u) 0 := by
  intro t _
  have ht := hasDerivAt_id' t
  have hx := ((ht.const_mul (u - 1)).const_add 1).sub ((ht.pow 2).const_mul (5 * u - 1))
  have hy := ht.const_mul (5 * u - 1)
  convert! ((hx.prodMk hy).prodMk (hasDerivAt_const t (0 : EmptyBlock))).hasDerivWithinAt using 1
  norm_num [path, closedLoop, joint, augment, S, A, Pi.pow_apply, cmd]
  constructor <;> ring

theorem small_value (t : ℝ) :
    value S A D (path (1 / 4) t) (3 / 4) (cmd (1 / 4) (3 / 4)).1 =
      -(17 * t + 3 * t ^ 2) / 16 := by
  rw [row]
  simp only [path, cmd]
  ring

theorem small_negative {t : ℝ} (ht : 0 < t) :
    ¬ (point (1 / 2) t (path (1 / 4) t)).Feasible (cmd (1 / 4) (3 / 4)) := by
  intro h
  have hv := ((feasible _ _ _ _).mp h).2.2
  have he := small_value t
  rw [row] at he
  change 0 ≤ -1 - 2 * (path (1 / 4) t).1.2 + 1 / 4 + 3 / 4 * (path (1 / 4) t).1.1 at hv
  simp only [cmd] at he
  linarith [sq_nonneg t]

theorem large_safe (t : ℝ) : 3 / 4 ≤ D.b (path 0 t).1 := by
  change 3 / 4 ≤ 1 + (0 - 1) * t - (5 * 0 - 1) * t ^ 2
  linarith [sq_nonneg (t - 1 / 2)]

theorem large_value (t : ℝ) :
    value S A D (path 0 t) 1 (cmd 0 1).1 = t + t ^ 2 := by
  rw [row]
  simp only [path, cmd]
  ring

theorem large_cost (t : ℝ) : (point 1 t (path 0 t)).cost (cmd 0 1) = 0 := by
  rw [cost]
  norm_num [cmd]

theorem large_optimal (t : ℝ) (ht : 0 ≤ t) :
    (point 1 t (path 0 t)).IsOptimal (cmd 0 1) := by
  constructor
  · refine (feasible _ _ _ _).mpr ⟨⟨le_rfl, zero_le_one⟩, zero_le_one, ?_⟩
    simp only [path, cmd]
    linarith [sq_nonneg t]
  · intro w _
    erw [large_cost, cost 1 t _ w]
    positivity

theorem large_unique (t : ℝ) (ht : 0 ≤ t) (w : Cmd)
    (hw : (point 1 t (path 0 t)).IsOptimal w) : w = cmd 0 1 := by
  have h := hw.2 _ (large_optimal t ht).1
  rw [large_cost, cost] at h
  refine Prod.ext (Prod.ext ?_ (Subsingleton.elim _ _))
    (Prod.ext ?_ (Subsingleton.elim _ _))
  · change w.1.1 = 0
    exact sq_eq_zero_iff.mp (by linarith [sq_nonneg (w.2.1 - 1), sq_nonneg w.1.1])
  · change w.2.1 = 1
    apply sub_eq_zero.mp
    exact sq_eq_zero_iff.mp (by linarith [sq_nonneg (w.2.1 - 1), sq_nonneg w.1.1])

/-- Remaining at the lower bound is optimal, not compulsory for feasibility. -/
theorem interior (q t : ℝ) (ht : 0 ≤ t) :
    (point q t (path 0 t)).Feasible (cmd (1 / 2) 1) := by
  rw [feasible]
  norm_num [cmd, path, mem_Icc]
  linarith [sq_nonneg t]

theorem small_optimal : (point (1 / 2) 0 start).IsOptimal (cmd (1 / 4) (3 / 4)) := by
  simpa only [show target (1 / 4) = 1 / 2 by norm_num [target], winner,
    show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] using optimal (a := 1 / 4) (by norm_num [mem_Ico])

theorem small_safe {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ D.b (path (1 / 4) t).1 := by
  have hx : D.b (path (1 / 4) t).1 = (1 - t) * (1 + t / 4) := by
    simp only [D, path]
    ring
  rw [hx]
  exact mul_nonneg (sub_nonneg.mpr ht.2) (add_nonneg zero_le_one (by linarith [ht.1]))

theorem endpoint : path (1 / 4) 1 = ((0, 1 / 4), 0) := by
  norm_num [path]

theorem upper (w : Cmd) (hu : w.1.1 ≤ 1) :
    value S A D (path (1 / 4) 1) w.2.1 w.1 ≤ -1 / 2 := by
  rw [row, endpoint]
  dsimp only
  linarith

theorem failed (q : ℝ) : ¬ (point q 1 (path (1 / 4) 1)).IsFeasible := by
  rintro ⟨w, hw⟩
  obtain ⟨hu, _, hm⟩ := (feasible _ _ _ _).mp hw
  have h := upper w hu.2
  rw [row] at h
  linarith

end

end PACBFSaturation
