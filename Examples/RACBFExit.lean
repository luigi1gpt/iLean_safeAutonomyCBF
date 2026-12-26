module

public import Examples.RACBFExitData
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Loss of feasibility without loss of the lower levels, §6.3.3

The bounds apply to every actual solution under the same fixed disturbance.
The margin at each time tests a fresh choice of both controls and slacks.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.RACBF.Gap
open Examples.ACC (gap rel)
open Examples.ACCResistance (table)
open Examples.PACBFACC (noisyRoad)
open Examples.RACBFACC (Cmd)
open Examples.RACBFHold (k)
open Examples.RACBFOptimalRun

namespace Examples.RACBFExit

@[expose] public noncomputable section

def dv (z : Cmd) (y : State) := table.acceleration y.1.1 z.1.1 + 9 / 10
def db (y : State) := table.vp - y.1.1 - 4

def rate (z : Cmd) (y : State) :=
  -(112 / 100) * dv z y + k * db y - (z.1.2 + y.2.2) / 50 +
    (5 + y.1.1 / 2) * dv z y / 1650

def firstRate (z : Cmd) (y : State) :=
  -dv z y - z.1.2 + k * (db y - y.2.2)

def Safe (y : State) : Prop :=
  y.1.1 ∈ Ioc 0 30 ∧ 128 ≤ gap table.l₀ y.1 ∧ y.2.1 < gap table.l₀ y.1 ∧
  7848 / 100000 ≤ first y ∧ 1 < y.2.1 ∧ 0 < y.2.2 + 1 / 10 * (y.2.1 - 1)

variable {z : Cmd} {f : ℝ → State}

private theorem derivatives (hf : Flow start z storm f)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 10)) :
    HasDerivWithinAt (fun s ↦ (f s).1.1) (dv z (f t)) (Icc 0 (1 / 10)) t ∧
    HasDerivWithinAt (fun s ↦ gap table.l₀ (f s).1) (db (f t)) (Icc 0 (1 / 10)) t ∧
    HasDerivWithinAt (fun s ↦ rel table.vp (f s).1) (-dv z (f t)) (Icc 0 (1 / 10)) t := by
  have h := hf.2.1.2 t ht
  have hv := (hasFDerivAt_fst (𝕜 := ℝ) (p := (f t).1)).comp_hasDerivWithinAt t h
  have hb := (hasFDerivAt_snd (𝕜 := ℝ) (p := (f t).1)).comp_hasDerivWithinAt t h
  exact ⟨hv, hb.sub_const table.l₀, hv.const_sub table.vp⟩

theorem safe_on (hz : Q.Feasible z) (hf : Flow start z storm f)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 10)) : Safe (f t) := by
  have d (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (1 / 10)) :
      HasDerivWithinAt (fun τ ↦ first (f τ)) (firstRate z (f s)) (Icc 0 (1 / 10)) s := by
    obtain ⟨_, hb, hd⟩ := derivatives hf s hs
    obtain ⟨hr, hq⟩ := hf.2.2 s hs
    exact (((hd.sub_const 4).sub hq).add ((hb.sub hr).const_mul k))
  have h (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (1 / 10)) : -952 / 10000 ≤ firstRate z (f s) := by
    obtain ⟨hv, ha, _⟩ := physical (ranges hz).1 hf.2.1 s hs
    have hu := (ranges hz).2.1.2
    have hq := (auxiliary hz hf s hs).1.2
    unfold firstRate dv k db
    rw [show table.vp = 1389/100 by rfl]
    linarith [ha.2, hv.2]
  have hl := margin_lower_on (dm := fun s ↦ firstRate z (f s)) d h ht
  simp only [hf.1, initial_values.1] at hl
  obtain ⟨hv, _, hb⟩ := physical (ranges hz).1 hf.2.1 t ht
  obtain ⟨hq, hr⟩ := auxiliary hz hf t ht
  refine ⟨⟨?_, ?_⟩, hb, ?_, ?_, ?_, ?_⟩ <;>
    linarith [ht.2, hv.1, hv.2, hq.1, hr.1, hr.2]

/-- Differentiate the least acceleration along the *actual* speed path. -/
private theorem brake_deriv (hz : Q.Feasible z) (hf : Flow start z storm f)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 10)) :
    HasDerivWithinAt (fun s ↦ table.acceleration (f s).1.1 (noisyRoad.lower s))
      (-((5 + (f t).1.1 / 2) * dv z (f t) / 1650)) (Icc 0 (1 / 10)) t := by
  have hv := (derivatives hf t ht).1
  have h := (((((hv.const_mul 5).const_add (1 / 10)).add
    ((hv.pow 2).div_const 4)).div_const 1650).const_sub (-(981 / 100) * (23 / 100)))
  have hEq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (1 / 10)) :=
    RACBFBraking.acceleration (RACBFBraking.noisy_brake s) (safe_on hz hf s hs).1.1
  convert! h.congr hEq (hEq t ht) using 1
  ring

theorem reserve_deriv (hz : Q.Feasible z) (hf : Flow start z storm f)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 10)) :
    HasDerivWithinAt (fun s ↦ reserve s (f s)) (rate z (f t)) (Icc 0 (1 / 10)) t := by
  obtain ⟨_, hb, hd⟩ := derivatives hf t ht
  obtain ⟨hr, hq⟩ := hf.2.2 t ht
  have h := hasDerivWithinAt_margin k 1 (1 / 10) 1 1 4 (9 / 10)
    hb hd hr hq (brake_deriv hz hf t ht)
  unfold rate
  rw [show -(112 / 100) * dv z (f t) + k * db (f t) - (z.1.2 + (f t).2.2) / 50 +
      (5 + (f t).1.1 / 2) * dv z (f t) / 1650 =
    marginRate k 1 (1 / 10) 1 (db (f t)) (-dv z (f t)) (f t).2.2 z.1.2
      (-((5 + (f t).1.1 / 2) * dv z (f t) / 1650)) by unfold marginRate k; ring]
  exact h

theorem rate_bound (hz : Q.Feasible z) (hf : Flow start z storm f)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 10)) : rate z (f t) ≤ -7936 / 100000 := by
  obtain ⟨hv, ha, _⟩ := physical (ranges hz).1 hf.2.1 t ht
  have hu := (ranges hz).2.1.1
  have hq := (auxiliary hz hf t ht).1.1
  have hn : (5 + (f t).1.1 / 2) * dv z (f t) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith [hv.1]) (by unfold dv; linarith [ha.2])
  unfold rate db k
  rw [show table.vp = 1389/100 by rfl]
  unfold dv at hn ⊢
  linarith [hv.1, ha.1]

theorem endpoint (hz : Q.Feasible z) (hf : Flow start z storm f) :
    reserve (1 / 10) (f (1 / 10)) ≤ 533 / 330000 - 7936 / 1000000 ∧
    reserve (1 / 10) (f (1 / 10)) < -632 / 100000 := by
  have h := margin_upper (m := fun s ↦ reserve s (f s)) (dm := fun s ↦ rate z (f s))
    (reserve_deriv hz hf) (rate_bound hz hf) (right_mem_Icc.mpr (by norm_num))
  rw [hf.1, initial_values.2.2] at h
  constructor <;> linarith

/-- Changing soft parameters or either control cannot repair
the endpoint hard conflict in the same family of programs. -/
theorem infeasible (hz : Q.Feasible z) (hf : Flow start z storm f)
    (η P target κ : ℝ) :
    let y := f (1 / 10)
    ¬ (RACBFACC.gained k η P target κ noisyRoad (1 / 10) 4 (9 / 10)
      y.1 y.2.1 y.2.2).IsFeasible := by
  intro y
  apply step_failure (m := fun s ↦ reserve s (f s)) (dm := fun s ↦ rate z (f s))
    (by norm_num : (0 : ℝ) ≤ 1 / 10) (reserve_deriv hz hf) (rate_bound hz hf) _
    (RACBFACC.feasible_iff ..)
  rw [hf.1, initial_values.2.2]
  norm_num

end
end Examples.RACBFExit
