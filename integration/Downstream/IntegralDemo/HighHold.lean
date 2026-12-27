module

import IntegralDemo.HighExtrema
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Applying the order-two hold theorem to a double integrator

Both systems start at rest on the boundary. The error and its first two
derivatives vanish. The model velocity reaches its displacement threshold
at time 1/2, earlier than the position.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven

namespace IntegralDemo.HighHold

noncomputable section

def path (t : ℝ) : E := (t ^ 2 / 2, t)
def T : Set ℝ := Icc 0 (1 / 2)
def M := highObserve (m := 2) P.c path path T 0 P.w P.v P.s

theorem matched : MatchesOutput (field S) P.A P.b univ univ 2 := by
  have hvel : S.lieF Prod.fst = Prod.snd := by
    funext z
    rw [lieF, fderiv_fst]
    rfl
  have hd : S.HasRelativeDegreeOn Prod.fst univ 2 := by
    refine ⟨univ_nonempty, by decide, ?_, ?_, ?_⟩
    · intro i hi z _
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact differentiableAt_fst
      · change DifferentiableAt ℝ (S.lieF Prod.fst) z
        rw [hvel]
        exact differentiableAt_snd
    · intro i hi z _
      obtain rfl : i = 0 := by omega
      rw [iteratedLieF_zero, lieG, fderiv_fst]
      rfl
    · intro z _
      change S.lieG (S.lieF Prod.fst) z ≠ 0
      rw [hvel, lieG, fderiv_snd]
      exact fun he ↦ one_ne_zero (show (1 : ℝ) = 0 from DFunLike.congr_fun he 1)
  exact ⟨hasInputDegreeOn_field_iff.mpr hd, hd⟩

theorem consistent (z : J) (u : ℝ) (d : E) : P.Consistent z u d := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact baseMap.differentiableAt
    · exact upperMap.differentiableAt
  · intro i hi
    obtain rfl : i = 0 := by omega
    change upper z = fderiv ℝ (⇑baseMap) z (P.velocity z u d) + base z
    rw [baseMap.hasFDerivAt.fderiv]
    change upper z = (z.1.2 + 0 + 0 + ((z.2 1).1 + 0 + 0)) + base z
    simp [upper]

theorem highest_ne (z : J) : P.highest z ≠ 0 := by
  rw [highest]
  exact fun he ↦ one_ne_zero (show (1 : ℝ) = 0 from DFunLike.congr_fun he (1, 0))

theorem unit_command : command P.dir (fun _ ↦ 1) = 1 := by
  simp [command, P]

theorem run : IsJointRunOn (field S) P.A (fun _ ↦ command P.dir (fun _ ↦ 1)) path path T := by
  rw [unit_command]
  have hd (t : ℝ) : HasDerivWithinAt path (field S (path t) 1) T t := by
    have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      convert ((hasDerivAt_id' t).pow 2).div_const 2 using 1
      ring
    have hv : field S (path t) 1 = (t, 1) := by simp [field, S, path]
    rw [hv]
    exact (hp.prodMk (hasDerivAt_id' t)).hasDerivWithinAt
  exact ⟨fun _ _ ↦ mem_univ _, fun t _ ↦ hd t, fun t _ ↦ hd t⟩

theorem zero_error : stateError path path = (fun _ ↦ (0 : E)) :=
  funext fun _ ↦ sub_self _

theorem smooth_error : ContDiffOn ℝ 2 (stateError path path) T := by
  rw [zero_error]
  exact contDiffOn_const

theorem initial : P.Safe (jetAt 2 path path T 0) := by
  intro i hi
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals simp [P, base, upper, jetAt, zero_error, path]

theorem inside {t : ℝ} (ht : t ∈ Ico (0 : ℝ) (1 / 2)) : M.Inside t := by
  rw [M, inside_highObserve_iff, zero_error]
  refine ⟨by simp [P], ?_, ?_⟩
  · intro k _ _ i
    norm_num [P]
  · rintro (_ | _)
    · have hpos : 0 ≤ t ^ 2 / 2 := by positivity
      simp [P, coord, path, abs_of_nonneg hpos]
      nlinarith [ht.1, ht.2]
    · simpa [P, coord, path, abs_of_nonneg ht.1] using ht.2

theorem first : FirstAfter M.Hit 0 (1 / 2) := by
  refine ⟨by norm_num, Or.inr (Or.inr ⟨true, ?_⟩), ?_⟩
  · norm_num [M, highObserve, P, coord, path]
  · exact fun _ ht ↦ (inside ⟨ht.1.le, ht.2⟩).not_hit

/-- The exact robust row is tight, while the value on the synchronized
trajectory has the additional contributions of both lower levels. -/
theorem terminal_value (t : ℝ) :
    P.terminal (jetAt 2 path path T t) (command P.dir (fun _ ↦ 1))
      (iteratedDerivWithin 2 (stateError path path) T t) = 1 + 2 * t + t ^ 2 / 2 := by
  rw [HighData.terminal, grad, unit_command]
  norm_num [jetAt, zero_error, upper, base, HighData.velocity, HighData.driftVec,
    HighData.inputVec, injectLast, P, S, path]
  ring

/-- Identify the terminal row with the derivative recursion of the physical
output, including the event endpoint. -/
theorem physical_terminal {t : ℝ} (ht : t ∈ T) :
    physicalLevel (P.b ∘ path) P.α T 2 t = 1 + 2 * t + t ^ 2 / 2 := by
  have hu : UniqueDiffOn ℝ T := uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1 / 2)
  have h := P.trace_eq_physical (by decide) run smooth_error hu
    (fun _ _ ↦ consistent _ _ _) (le_refl 2) ht
  rw [← h, HighData.trace, ite_eq_right (lt_irrefl 2)]
  exact terminal_value t

/-- Direct use of Theorem 7.2 on the full closed hold. The degree check
above is independent of the required consistency calculation. -/
theorem confirmed : ∀ t ∈ T, 0 ≤ P.b (path t) ∧ P.Safe (jetAt 2 path path T t) ∧
    0 ≤ P.terminal (jetAt 2 path path T t) (command P.dir (fun _ ↦ 1))
      (iteratedDerivWithin 2 (stateError path path) T t) := by
  exact theorem72_on_hold (F := field S) (x := path) (y := path) (a := 0) (b := 1 / 2)
    (by decide) exact_bounds row (fun _ _ ↦ mem_univ _) (by norm_num [P, path]; rfl)
    run smooth_error (fun _ _ ↦ consistent _ _ _) (fun _ _ ↦ highest_ne _)
    (fun _ _ _ hz ↦ hz.le) rfl initial (inside ⟨le_rfl, by norm_num⟩) first

/-- Stop at any positive time before first contact. The monitor and the
physical recursion are both recomputed with derivatives on the shorter
domain, including the new endpoint. -/
theorem before_contact {c t : ℝ} (hc : 0 < c) (hc' : c < 1 / 2) (ht : t ∈ Icc 0 c) :
    ∀ i ≤ 2, 0 ≤ physicalLevel (P.b ∘ path) P.α (Icc 0 c) i t := by
  have hsub : Icc 0 c ⊆ T := Icc_subset_Icc le_rfl hc'.le
  have hr : IsJointRunOn (field S) P.A (fun _ ↦ command P.dir (fun _ ↦ 1))
      path path (Icc 0 c) := by
    exact ⟨fun s h ↦ run.admissible s (hsub h),
      fun s h ↦ (run.plant s (hsub h)).mono hsub,
      fun s h ↦ (run.model s (hsub h)).mono hsub⟩
  have he := smooth_error.mono hsub
  have hstart : P.Safe (jetAt 2 path path (Icc 0 c) 0) := by
    have eq : jetAt 2 path path (Icc 0 c) 0 = jetAt 2 path path T 0 := by
      refine Prod.ext rfl (funext fun i ↦ ?_)
      simp [jetAt, zero_error]
    exact eq.symm ▸ initial
  have hin (s : ℝ) (hs : s ∈ Icc 0 c) :
      (highObserve (m := 2) P.c path path (Icc 0 c) 0 P.w P.v P.s).Inside s := by
    have hm := inside ⟨hs.1, hs.2.trans_lt hc'⟩
    rw [M, inside_highObserve_iff] at hm
    refine ⟨hm.1, ?_, hm.2.2⟩
    intro k _ _ i
    simp [highObserve, zero_error, P]
  have ha := theorem72_no_hit (F := field S) (x := path) (y := path)
    (by decide) hc exact_bounds.bound row (fun _ _ ↦ mem_univ _) (by norm_num [P, path]; rfl)
    hr he (fun _ _ ↦ consistent _ _ _) (fun _ _ ↦ .inr (highest_ne _))
    (fun _ _ _ hz ↦ hz.le) rfl hstart (hin 0 ⟨le_rfl, hc.le⟩)
    (fun q hq ↦ (hin q ⟨hq.1.le, hq.2⟩).not_hit)
  exact (P.physical_iff (by decide) hr he (uniqueDiffOn_Icc hc)
    (fun _ _ ↦ consistent _ _ _) ht).mpr (ha t ht).2

end

end IntegralDemo.HighHold
