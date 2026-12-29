module

public import IntegralDemo.HighModel
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Braking to rest on two closed domains

Use a single physical path. At the contact its velocity has distinct
one-sided derivatives. The output and its first layer agree on both sides.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ModelMatching
open SafeAutonomyCBF.EventDriven IntegralDemo.HighHold

namespace IntegralDemo.BrakeTail

@[expose] public noncomputable section

def braking (t : ℝ) : E := (4 + t - t ^ 2 / 2, 1 - t)

def path (t : ℝ) : E := if t ≤ 1 then braking t else (9/2, 0)

theorem on_brake {t : ℝ} (ht : t ≤ 1) : path t = braking t := ite_eq_left ht

theorem on_rest {t : ℝ} (ht : 1 ≤ t) : path t = (9/2, 0) := by
  rcases ht.eq_or_lt with rfl | h
  · norm_num [path, braking]
  · exact ite_eq_right h.not_ge

theorem start : path 0 = (4, 1) := by norm_num [path, braking]

theorem brake_run :
    IsJointRunOn (field S) S (fun _ ↦ -1) path path (Icc 0 1) := by
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt path (field S (path t) (-1)) (Icc 0 1) t := by
    have hp : HasDerivAt (fun s : ℝ ↦ 4 + s - s ^ 2 / 2) (1 - t) t := by
      convert ((hasDerivAt_id' t).const_add 4).sub
        (((hasDerivAt_id' t).pow 2).div_const 2) using 1
      ring
    have hv : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id' t).const_sub 1
    rw [show field S (path t) (-1) = (1 - t, -1) by simp [field, S, on_brake ht.2, braking]]
    exact (hp.prodMk hv).hasDerivWithinAt.congr
      (fun s hs ↦ on_brake hs.2) (on_brake ht.2)
  exact ⟨fun _ _ ↦ mem_univ _, hd, hd⟩

theorem rest_run :
    IsJointRunOn (field S) S (fun _ ↦ 0) path path (Ici 1) := by
  have hd (t : ℝ) (ht : t ∈ Ici (1 : ℝ)) :
      HasDerivWithinAt path (field S (path t) 0) (Ici 1) t := by
    rw [show field S (path t) 0 = 0 by simp [field, S, on_rest ht]]
    exact (hasDerivAt_const t ((9/2, 0) : E)).hasDerivWithinAt.congr
      (fun s hs ↦ on_rest hs) (on_rest ht)
  exact ⟨fun _ _ ↦ mem_univ _, hd, hd⟩

variable {T : Set ℝ} {u t : ℝ}

/-- Compute the physical levels from the ODE on the specified side.
No global acceleration at the switch is needed. -/
theorem levels (run : IsJointRunOn (field S) S (fun _ ↦ u) path path T)
    (hu : UniqueDiffOn ℝ T) (ht : t ∈ T) :
    physicalLevel (Prod.fst ∘ path) P.α T 1 t = (path t).2 + (path t).1 ∧
    physicalLevel (Prod.fst ∘ path) P.α T 2 t = (path t).1 + 2 * (path t).2 + u := by
  have hp (s : ℝ) (hs : s ∈ T) :
      HasDerivWithinAt (Prod.fst ∘ path) (path s).2 T s := by
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := path s)).comp_hasDerivWithinAt s (run.plant s hs)
    simpa [field, S] using h
  have hv : HasDerivWithinAt (Prod.snd ∘ path) u T t := by
    have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := path t)).comp_hasDerivWithinAt t (run.plant t ht)
    simpa [field, S] using h
  have h₁ : EqOn (physicalLevel (Prod.fst ∘ path) P.α T 1)
      (fun s ↦ (path s).2 + (path s).1) T := by
    intro s hs
    change derivWithin (Prod.fst ∘ path) T s + (path s).1 = _
    rw [(hp s hs).derivWithin (hu s hs)]
  have hd : HasDerivWithinAt (physicalLevel (Prod.fst ∘ path) P.α T 1)
      (u + (path t).2) T t := (hv.add (hp t ht)).congr h₁ (h₁ ht)
  refine ⟨h₁ ht, ?_⟩
  change derivWithin (physicalLevel (Prod.fst ∘ path) P.α T 1) T t +
    physicalLevel (Prod.fst ∘ path) P.α T 1 t = _
  rw [hd.derivWithin (hu t ht), h₁ ht]
  ring

theorem initial : ∀ i < 2, 0 ≤ physicalLevel (Prod.fst ∘ path) P.α (Icc 0 1) i 0 := by
  intro i hi
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · change 0 ≤ (path 0).1
    rw [start]
    norm_num
  · rw [(levels brake_run (uniqueDiffOn_Icc zero_lt_one) (left_mem_Icc.mpr zero_le_one)).1,
      start]
    norm_num

/-- Both constrained levels equal 9/2 at the switch. The last row jumps
from 7/2 to 9/2, without any need to match it across the two domains. -/
theorem switch_values :
    path 1 = (9/2, 0) ∧
    physicalLevel (Prod.fst ∘ path) P.α (Icc 0 1) 1 1 = 9/2 ∧
    physicalLevel (Prod.fst ∘ path) P.α (Ici 1) 1 1 = 9/2 ∧
    physicalLevel (Prod.fst ∘ path) P.α (Icc 0 1) 2 1 = 7/2 ∧
    physicalLevel (Prod.fst ∘ path) P.α (Ici 1) 2 1 = 9/2 := by
  obtain ⟨hl, hl'⟩ := levels brake_run (uniqueDiffOn_Icc zero_lt_one)
    (right_mem_Icc.mpr zero_le_one)
  obtain ⟨hr, hr'⟩ := levels rest_run (uniqueDiffOn_Ici 1) self_mem_Ici
  rw [hl, hr, hl', hr', on_rest le_rfl]
  norm_num

theorem link : LayerLink (Prod.fst ∘ path) P.α 2 (Icc 0 1) (Ici 1) 1 := by
  intro i hi
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact le_rfl
  · rw [switch_values.2.1, switch_values.2.2.1]

end

end IntegralDemo.BrakeTail
