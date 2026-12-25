module

import ILeanSafeAutonomyCBF.Synthesis.AdaptiveSimulation
import all Tests.Counterexamples.PACBFActivation
import all Tests.Counterexamples.PACBFContact
import all Tests.Counterexamples.RACBFHorizon
import all Tests.RACBFRecursion
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Section 6.3.2: sampled comparison on a common integrator

Counterexamples 122 and 126 first exercise the two interfaces separately.
Then replace only the controller on the physical problem of 126. Use a
PACBF with no dynamic weights, terminal target one and the same moving box.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.AdaptiveComparison
open Sampled (penalty penalty_iff relaxation relaxation_iff all_transfer some_transfer)

namespace Tests.AdaptiveSimulation

noncomputable section

section Separate

open Counterexamples.PACBFActivation Examples.PACBFActivation

theorem activation :
    (point 0 (path 0)).IsOptimal z₀ ∧
      ¬(penalty (fun k ↦ point k) step).AllRuns 1 0 (path 0) := by
  have h := counterexample122.2.2.2.2.2.2.2.2.2.2
  exact ⟨h.1, mt (penalty_iff _ _).mp h.2.2.2.2.2⟩

end Separate

open Counterexamples.RACBFHorizon Tests.RACBFRecursion
open Counterexamples.PACBFContact (Z D A)

theorem shrinking :
    B.Admissible (1, 1) 1 state control ∧
    (relaxation B grid).AllRuns 1 0 (1, 1) ∧ ¬(relaxation B grid).AllRuns 2 0 (1, 1) :=
  ⟨counterexample126.2.2.2.2.2.2.1, (relaxation_iff _ _).mpr two_steps.1,
    mt (relaxation_iff _ _).mp two_steps.2.1⟩

abbrev X := ℝ × Z
abbrev W := PACBF.Choice (ℝ × Z) 0

def decision (u p : ℝ) : W := ((u, 0), p, 0)

def q (t : ℝ) (x : X) : PACBF.Program (ℝ × Z) 0 :=
  PACBF.atPoint B.plant A D t x (B.bounds.atTime t).inputs (fun _ ↦ 0)
    (fun z ↦ z.1.1 ^ 2 + (z.2.1 - 1) ^ 2)

theorem box (t : ℝ) (x : X) (z : W) :
    (q t x).Feasible z ↔ z.1.1 ∈ Icc (-3) (6 - 8 * t) ∧ 0 ≤ z.2.1 ∧
      0 ≤ z.1.1 + z.2.1 * x.1 := by
  have hr : PACBF.value B.plant A D x z.2.1 z.1 = z.1.1 + z.2.1 * x.1 := by
    change (PACBF.joint B.plant A).lieF Prod.fst x +
      (PACBF.joint B.plant A).lieG Prod.fst x z.1 + z.2.1 * x.1 = _
    rw [ControlAffineSystem.lieF, ControlAffineSystem.lieG,
      (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).fderiv]
    change 0 + 0 + z.1.1 + z.2.1 * x.1 = _
    simp
  unfold q
  erw [PACBF.atPoint_feasible_iff]
  constructor
  · exact fun h ↦ ⟨h.2.1 (), h.2.2.1, hr ▸ h.1.2⟩
  · rintro ⟨hu, hp, he⟩
    refine ⟨⟨⟨mem_univ _, mem_univ _, ?_⟩, hr.symm ▸ he⟩, fun _ ↦ hu, hp, ?_⟩
    · intro j hj
      change j + 1 < 1 at hj
      omega
    · exact fun i ↦ Fin.elim0 i

/-- At the stationary state the penalty controller accepts the whole box.
The RACBF cannot realize u = −3 there, even with unrestricted ν and δ. -/
theorem strict_projection (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    {u | ∃ ν δ, (B.point t (1, 1)).Feasible ((u, ν), δ)} ⊂
      {u | ∃ p, (q t (1, 0)).Feasible (decision u p)} := by
  constructor
  · rintro u ⟨ν, δ, h⟩
    refine ⟨3, (box _ _ _).mpr ⟨((feasible _ _ _).mp h).1, by norm_num [decision], ?_⟩⟩
    have hh : -3 ≤ u := ((feasible _ _ _).mp h).1.1
    change 0 ≤ u + 3 * 1
    linarith
  · intro h
    have hm : (q t (1, 0)).Feasible (decision (-3) 3) := by
      rw [box]
      norm_num [decision]
      linarith [ht.2]
    obtain ⟨ν, δ, hv⟩ := h (show ∃ p, (q t (1, 0)).Feasible (decision (-3) p) from ⟨3, hm⟩)
    have hx := (feasible _ _ _).mp hv
    have hx' := hx.2
    change 0 ≤ ν + 1 ∧ ν + 1 ≤ -3 + 1 ∧ _ at hx'
    linarith [hx'.1, hx'.2.1]

def z : W := decision 0 1

theorem best {t : ℝ} (ht : t ≤ 3 / 4) (w : W) :
    (q t (1, 0)).IsOptimal w ↔ w = z := by
  have hf : (q t (1, 0)).Feasible z := by
    rw [box]
    norm_num [z, decision]
    linarith
  have he (v : W) : (q t (1, 0)).cost v = v.1.1 ^ 2 + (v.2.1 - 1) ^ 2 := rfl
  have hz : (q t (1, 0)).cost z = 0 := by norm_num [he, z, decision]
  constructor
  · intro h
    have hm := h.2 _ hf
    rw [hz, he] at hm
    refine Prod.ext (Prod.ext ?_ (Subsingleton.elim _ _)) (Prod.ext ?_ (Subsingleton.elim _ _))
    · change w.1.1 = 0
      exact sq_eq_zero_iff.mp (by linarith [sq_nonneg (w.2.1 - 1), sq_nonneg w.1.1])
    · change w.2.1 = 1
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by
      linarith [sq_nonneg (w.2.1 - 1), sq_nonneg w.1.1]))
  · rintro rfl
    refine ⟨hf, fun v _ ↦ ?_⟩
    rw [hz, he]
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)

def tick (i : ℕ) : ℝ := i / 4

def flow (i : ℕ) (a : X) (w : W) (t : ℝ) : X := (a.1 + (t - tick i) * w.1.1, a.2)

theorem physical_segment (i : ℕ) (a : X) (w : W) :
    flow i a w (tick i) = a ∧
      IsSolutionOn ((PACBF.joint B.plant A).closedLoop (fun _ ↦ w.1))
        (flow i a w) (Icc (tick i) (tick (i + 1))) := by
  refine ⟨by simp [flow], ?_⟩
  intro t _
  change HasDerivWithinAt _ (0 + 0 + w.1.1, (0 : Z) + 0) _ _
  rw [zero_add, zero_add, zero_add]
  have hd := (((hasDerivAt_id' t).sub_const (tick i)).mul_const w.1.1).const_add a.1
  rw [one_mul] at hd
  exact (hd.prodMk (hasDerivAt_const t a.2)).hasDerivWithinAt

/-- The closed-form physical solution is checked over the whole hold. -/
def advance (i : ℕ) (a : X) (w : W) (b : X) : Prop :=
  (∀ t ∈ Icc (tick i) (tick (i + 1)),
    0 ≤ (flow i a w t).1 ∧ (q t (flow i a w t)).Feasible w) ∧
  b = flow i a w (tick (i + 1))

def P := penalty (fun i ↦ q (tick i)) advance
def R := relaxation B tick

theorem early (i : ℕ) (hi : i ≤ 3) : tick i ≤ 3 / 4 := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast hi

theorem move (i : ℕ) (hi : i < 3) : advance i (1, 0) z (1, 0) := by
  have hh (t : ℝ) : flow i (1, 0) z t = (1, 0) := by simp [flow, z, decision]
  refine ⟨fun t ht ↦ ?_, (hh _).symm⟩
  rw [hh]
  exact ⟨zero_le_one, ((best (ht.2.trans (early _ hi)) z).mpr rfl).1⟩

def link (i : ℕ) (a : State) (b : X) := i ≤ 3 ∧ a = (1, 1) ∧ b = (1, 0)

private theorem through_relaxation {n : ℕ} (hn : n ≤ 3) : R.AllRuns n 0 (1, 1) := by
  have hm : StrictMono tick := fun _ _ h ↦
    div_lt_div_of_pos_right (Nat.cast_lt.mpr h) (by norm_num)
  exact (relaxation_iff B tick).mpr
    ((recursive_iff tick (by norm_num [tick]) hm n).mpr (early _ hn))

/-- Transfer every prefix up to three steps from counterexample 126 to the PACBF
on the same integrator and moving box, using optimal executions. -/
theorem through {n : ℕ} (hn : n ≤ 3) : P.AllRuns n 0 (1, 0) := by
  refine all_transfer (L := link) (T := 3) ?_ ?_ ?_ (by omega)
    ⟨rfl, by decide, rfl, rfl⟩ (through_relaxation hn)
  · rintro i a b ⟨_, hi, rfl, rfl⟩ _
    exact ⟨z, ((best (early i hi) z).mpr rfl).1⟩
  · rintro i hi a b ⟨_, _, rfl, rfl⟩ _
    exact ⟨z, (best (early i hi.le) z).mpr rfl⟩
  · rintro i hi a b ⟨_, _, rfl, rfl⟩ v hv
    obtain rfl := (best (early i hi.le) v).mp hv
    refine ⟨0, (idle_optimal _ (early i hi.le) 0).mpr rfl, rfl,
      fun _ ↦ ⟨(1, 0), move i hi⟩, ?_⟩
    intro b hb
    have he : b = (1, 0) := hb.2.trans (by simp [flow, z, decision])
    subst b
    exact ⟨stationary, idle _ _, fun _ ↦ ⟨trivial, rfl, hi, rfl, rfl⟩⟩

/-- The existential rule also works in the other direction on this
prefix. It does not by itself imply the universal assertion. -/
theorem back : R.SomeRun 3 0 (1, 1) := by
  refine some_transfer (L := fun i a b ↦ link i b a) (T := 3) ?_ ?_ (by decide)
    ⟨rfl, by decide, rfl, rfl⟩ (P.some_of_all (through le_rfl))
  · rintro i a b ⟨_, hi, hb, ha⟩ _
    subst a b
    exact ⟨0, ((idle_optimal _ (early i hi) 0).mpr rfl).1⟩
  · rintro i hi a b ⟨_, _, hb, ha⟩ w c hw hc _
    subst a b
    obtain rfl := (best (early i hi.le) w).mp hw
    have he : c = (1, 0) := hc.2.trans (by simp [flow, z, decision])
    subst c
    refine ⟨0, stationary, rfl, (idle_optimal _ (early i hi.le) 0).mpr rfl,
      idle _ _, fun t ht ↦ ?_, rfl, hi, rfl, rfl⟩
    exact ⟨zero_le_one, ((idle_optimal t (ht.2.trans (early _ hi)) 0).mpr rfl).1.1⟩

/-- A held zero input fits the moving upper bound only through tick 3. -/
private theorem last_index {i : ℕ} (h : 0 ≤ 6 - 8 * tick i) : i ≤ 3 := by
  unfold tick at h
  have hi : (i : ℝ) ≤ 3 := by linarith
  exact_mod_cast hi

private theorem p_limit {n i : ℕ} (hi : i ≤ 3) (a : P.SomeRun n i (1, 0)) :
    i + n ≤ 3 := by
  induction n generalizing i with
  | zero => exact hi
  | succ n ih =>
    obtain ⟨w, b, hw, hb, _, tail⟩ := a
    obtain rfl := (best (early i hi) w).mp hw
    have he : b = (1, 0) := hb.2.trans (by simp [flow, z, decision])
    subst b
    have ht : tick i ≤ tick (i + 1) := by simp [tick]; linarith
    have h := ((box _ _ _).mp (hb.1 _ (right_mem_Icc.mpr ht)).2).1.2
    have hn := ih (last_index (i := i + 1) h) tail
    omega

private theorem r_limit {n i : ℕ} (hi : i ≤ 3) (a : R.SomeRun n i (1, 1)) :
    i + n ≤ 3 := by
  induction n generalizing i with
  | zero => exact hi
  | succ n ih =>
    obtain ⟨w, y, hw, hy, hv, tail⟩ := a
    obtain rfl := (idle_optimal _ (early i hi) w).mp hw
    have ht : tick i ≤ tick (i + 1) := by simp [tick]; linarith
    have h : 0 ≤ 6 - 8 * tick (i + 1) :=
      ((hv _ (right_mem_Icc.mpr ht)).2.2 ()).2
    have he := fixed (s := tick i) (d := tick (i + 1)) (p := y)
      hy _ (right_mem_Icc.mpr ht)
    change R.SomeRun n (i + 1) (y (tick (i + 1))) at tail
    rw [he] at tail
    have hn := ih (last_index h) tail
    omega

/-- Both quantifiers and both methods have the same exact cutoff on this
grid, even though their instantaneous command projections differ. -/
theorem exact_horizon (n : ℕ) :
    (P.SomeRun n 0 (1, 0) ↔ n ≤ 3) ∧ (P.AllRuns n 0 (1, 0) ↔ n ≤ 3) ∧
    (R.SomeRun n 0 (1, 1) ↔ n ≤ 3) ∧ (R.AllRuns n 0 (1, 1) ↔ n ≤ 3) := by
  have pn : P.SomeRun n 0 (1, 0) → n ≤ 3 := fun a ↦ by
    simpa using p_limit (by decide : 0 ≤ (3 : ℕ)) a
  have rn : R.SomeRun n 0 (1, 1) → n ≤ 3 := fun a ↦ by
    simpa using r_limit (by decide : 0 ≤ (3 : ℕ)) a
  have pa : n ≤ 3 → P.AllRuns n 0 (1, 0) := through
  have ra : n ≤ 3 → R.AllRuns n 0 (1, 1) := through_relaxation
  exact ⟨⟨pn, fun h ↦ P.some_of_all (pa h)⟩, ⟨fun h ↦ pn (P.some_of_all h), pa⟩,
    ⟨rn, fun h ↦ R.some_of_all (ra h)⟩, ⟨fun h ↦ rn (R.some_of_all h), ra⟩⟩

/-! On a different, constant box choose Q = 0 in (6.21). The physical
minimizer is −1. Both last penalties 1 and 2 are optimal, but only the
latter of these two preserves the row for a quarter second. -/

def tied (t : ℝ) (x : X) : PACBF.Program (ℝ × Z) 0 :=
  PACBF.atPoint B.plant A D t x (Icc (-3) (-1)) (fun _ ↦ 0) (fun w ↦ w.1.1 ^ 2)

def moveTied (i : ℕ) (a : X) (w : W) (b : X) : Prop :=
  (∀ t ∈ Icc (tick i) (tick (i + 1)),
    0 ≤ (flow i a w t).1 ∧ (tied t (flow i a w t)).Feasible w) ∧
  b = flow i a w (tick (i + 1))

def ties := penalty (fun i ↦ tied (tick i)) moveTied

theorem along {p t : ℝ} (hp : 1 ≤ p) (ht : t ∈ Icc (0 : ℝ) (1 / 4)) :
    (tied t (flow 0 (1, 0) (decision (-1) p) t)).Feasible (decision (-1) p) ↔
      1 ≤ p * (1 - t) := by
  let a := flow 0 (1, 0) (decision (-1) p) t
  let w := decision (-1) p
  have eq : (tied t a).Feasible w ↔ (q t a).Feasible w := by
    have htied : w.1.1 ∈ Icc (-3 : ℝ) (-1) := by norm_num [w, decision]
    have hq : w.1.1 ∈ (B.bounds.atTime t).inputs := by
      intro _
      change (-3 : ℝ) ≤ -1 ∧ -1 ≤ 6 - 8 * t
      constructor <;> linarith [ht.2]
    unfold tied q
    erw [PACBF.atPoint_feasible_iff, PACBF.atPoint_feasible_iff]
    exact and_congr_right fun _ ↦ and_congr (iff_of_true htied hq) Iff.rfl
  rw [eq, box]
  norm_num [a, w, flow, tick, decision, sub_eq_add_neg]
  constructor
  · intro h
    linarith [h.2.2]
  · intro h
    refine ⟨?_, ?_, ?_⟩ <;> linarith [ht.2]

theorem optimal_tied {p : ℝ} (hp : 1 ≤ p) : ties.optimal 0 (1, 0) (decision (-1) p) := by
  have hf := (along hp (left_mem_Icc.mpr (by norm_num))).mpr (by simpa)
  have h0 := (physical_segment 0 (1, 0) (decision (-1) p)).1
  rw [show tick 0 = 0 by norm_num [tick]] at h0
  rw [h0] at hf
  change (tied (tick 0) (1, 0)).IsOptimal (decision (-1) p)
  rw [show tick 0 = 0 by norm_num [tick]]
  refine ⟨hf, fun v hv ↦ ?_⟩
  have hx : v.1.1 ≤ -1 := hv.1.2.2
  change (-1 : ℝ) ^ 2 ≤ v.1.1 ^ 2
  nlinarith

theorem tie_separation : ties.SomeRun 1 0 (1, 0) ∧ ¬ ties.AllRuns 1 0 (1, 0) := by
  constructor
  · let w := decision (-1) 2
    have run (t : ℝ) (ht : t ∈ Icc (tick 0) (tick (0 + 1))) :
        0 ≤ (flow 0 (1, 0) w t).1 ∧ (tied t (flow 0 (1, 0) w t)).Feasible w := by
      norm_num [tick] at ht
      refine ⟨?_, (along (by norm_num : (1 : ℝ) ≤ 2) ht).mpr ?_⟩
      · norm_num [flow, w, decision, tick]
        linarith [ht.2]
      · linarith [ht.2]
    exact ⟨w, _, optimal_tied (by norm_num), ⟨run, rfl⟩, trivial, w,
      (run _ (right_mem_Icc.mpr (by norm_num [tick]))).2⟩
  · intro h
    obtain ⟨b, hb⟩ := (h.2 _ (optimal_tied le_rfl)).1
    have ht := (along le_rfl (right_mem_Icc.mpr (by norm_num))).mp
      (hb.1 _ (by norm_num [tick])).2
    norm_num at ht

/-- Keeping the first three optimal samples, relaxing optimality at the
fourth tick admits an actual PACBF continuation. At the same physical
state the RACBF cannot even find a feasible constant command for the
last quarter. Its initial main and auxiliary inequalities force u ≥ −1,
whereas the final box requires u ≤ −2. -/
theorem last_hold :
    advance 3 (1, 0) (decision (-2) 4) (1 / 2, 0) ∧
    (q (tick 4) (1 / 2, 0)).IsFeasible ∧
    ¬ (q (tick 3) (1, 0)).IsOptimal (decision (-2) 4) ∧
    ¬ ∃ w y, (B.point (tick 3) (1, 1)).Feasible w ∧
      B.Hold (tick 3) (tick 4) (1, 1) w.1 y ∧ w.1 ∈ (B.point (tick 4) (y (tick 4))).hard := by
  have ha : advance 3 (1, 0) (decision (-2) 4) (1 / 2, 0) := by
    refine ⟨fun t ht ↦ ?_, by norm_num [flow, tick, decision]⟩
    rw [box]
    norm_num [flow, tick, decision] at ht ⊢
    constructor
    · linarith [ht.2]
    · constructor <;> linarith [ht.2]
  refine ⟨ha, ⟨decision (-2) 4, ?_⟩, ?_, ?_⟩
  · rw [ha.2]
    exact (ha.1 _ (right_mem_Icc.mpr (by norm_num [tick]))).2
  · rw [best (early 3 le_rfl)]
    intro he
    have hh : (-2 : ℝ) = 0 := congrArg (fun w : W ↦ w.1.1) he
    norm_num at hh
  · rintro ⟨w, y, hw, _, he⟩
    have hh := (feasible _ _ _).mp hw
    have hu : w.1.1 ≤ 6 - 8 * tick 4 := (he.2 ()).2
    norm_num [tick] at hh hu
    linarith [hh.2.1, hh.2.2.1]

end

end Tests.AdaptiveSimulation
