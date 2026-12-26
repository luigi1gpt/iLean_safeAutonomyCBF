module

import ILeanSafeAutonomyCBF
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Retargeting an optimal sampled controller

Use the exact update for x' = u - 1, 0 ≤ u ≤ 1. For both targets the
first hold lasts one second and subsequent holds last half a second.
The larger target saturates forever. The smaller target selects another
first successor, yet both remain in the same continuation domain.
-/

open Set SafeAutonomyCBF.PACBF

namespace IntegralDemo.PACBFRetarget

noncomputable section

abbrev Cmd := Choice ℝ 0

def Q (q : ℝ) (_ : ℕ) (x : ℝ) : Program ℝ 0 where
  domain := Icc 0 1
  offset u := u - 1
  slope := x
  soft _ := 0
  cost w := (w.1 ^ 2 + (w.2.1 - q) ^ 2) / 2

def step (i : ℕ) (x : ℝ) (w : Cmd) (y : ℝ) : Prop :=
  y = x + (if i = 0 then 1 else 1 / 2) * (w.1 - 1)

def K (i : ℕ) : Set ℝ := if i = 0 then {1} else Icc 0 1

def control (q x : ℝ) : ℝ := (1 - q * x) / (1 + x ^ 2)

def best (q x : ℝ) : Cmd := (control q x, q + x * control q x, 0)

variable {q x : ℝ} {i : ℕ}

theorem unit (hx : x ∈ K i) : x ∈ Icc (0 : ℝ) 1 := by
  unfold K at hx
  split at hx
  · rw [mem_singleton_iff] at hx
    exact hx.symm ▸ right_mem_Icc.mpr zero_le_one
  · exact hx

theorem input (hq : q ∈ Icc (0 : ℝ) 1) (hx : x ∈ K i) :
    control q x ∈ Icc (0 : ℝ) 1 := by
  have hu := unit hx
  have h := (mul_le_of_le_one_left hu.1 hq.2).trans hu.2
  unfold control
  refine ⟨div_nonneg (sub_nonneg.mpr h) (by positivity), ?_⟩
  exact (div_le_one (by positivity)).mpr (by linarith [mul_nonneg hq.1 hu.1, sq_nonneg x])

theorem active (q x : ℝ) :
    control q x - 1 + (q + x * control q x) * x = 0 := by
  have h := div_mul_cancel₀ (1 - q * x) (show 1 + x ^ 2 ≠ 0 by positivity)
  unfold control
  linarith

theorem gap (hq : q ∈ Icc (0 : ℝ) 1) (hx : x ∈ K i)
    (w : Cmd) (hw : (Q q i x).Feasible w) :
    ((w.1 - control q x) ^ 2 + (w.2.1 - (q + x * control q x)) ^ 2) / 2 ≤
      (Q q i x).cost w - (Q q i x).cost (best q x) := by
  have hrow : 0 ≤ w.1 - 1 + w.2.1 * x := hw.2.2.1
  have h := mul_nonneg (input hq hx).1 hrow
  simp only [Q, best]
  linarith [mul_eq_zero_of_right (control q x) (active q x)]

theorem optimum (hq : q ∈ Icc (0 : ℝ) 1) (hx : x ∈ K i) :
    (Q q i x).IsOptimal (best q x) := by
  refine ⟨⟨input hq hx, add_nonneg hq.1 (mul_nonneg (unit hx).1 (input hq hx).1),
    (active q x).ge, fun j ↦ j.elim0⟩, fun w hw ↦ sub_nonneg.mp ?_⟩
  exact le_trans (by positivity) (gap hq hx w hw)

theorem forced (hq : q ∈ Icc (0 : ℝ) 1) (hx : x ∈ K i)
    {w : Cmd} (hw : (Q q i x).IsOptimal w) : w.1 = control q x := by
  have h := (gap hq hx w hw.1).trans (sub_nonpos.mpr (hw.2 _ (optimum hq hx).1))
  apply sub_eq_zero.mp
  apply sq_eq_zero_iff.mp
  linarith [sq_nonneg (w.1 - control q x), sq_nonneg (w.2.1 - (q + x * control q x))]

theorem stay (hq : q ∈ Icc (0 : ℝ) 1) (hx : x ∈ K i)
    {w : Cmd} (hw : (Q q i x).IsOptimal w) {y : ℝ} (hy : step i x w y) :
    y ∈ K (i + 1) := by
  rw [K, ite_eq_right (Nat.succ_ne_zero i)]
  rw [step, forced hq hx hw] at hy
  have hu := input hq hx
  by_cases hi : i = 0
  · rw [K, ite_eq_left hi, mem_singleton_iff] at hx
    rw [ite_eq_left hi, hx] at hy
    rw [hx] at hu
    rw [hy, one_mul, add_sub_cancel]
    exact hu
  · rw [ite_eq_right hi] at hy
    have hb := unit hx
    have hr : q + x * control q x ≤ 2 := by
      linarith [hq.2, hb.2, mul_le_of_le_one_right hb.1 hu.2]
    constructor
    · linarith [active q x, mul_le_mul_of_nonneg_right hr hb.1]
    · linarith [hb.2, hu.2]

open Program

theorem advance (hq : q ∈ Icc (0 : ℝ) 1) (hx : x ∈ K i) :
    CanAdvance (Q q) step i x :=
  ⟨⟨_, optimum hq hx⟩, fun _ _ ↦ ⟨_, rfl⟩⟩

theorem reference (T : ℕ) : InvariantThrough (Q 1) step K T := by
  have h : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  exact ⟨fun j _ y hy ↦ (Q 1 j y).isFeasible_iff.mp ⟨_, (optimum h hy).1⟩,
    fun _ _ _ hy ↦ (advance h hy).1, fun _ _ _ hy ↦ (advance h hy).2,
    fun _ _ _ hy _ hw _ hs ↦ stay h hy hw hs⟩

theorem common (T : ℕ) (hq : q ∈ Icc (0 : ℝ) 1) :
    InvariantThrough (Q q) step K T := by
  apply (reference T).retarget
  · exact fun y _ h ↦ ((Q 1 T y).retarget_iff (Q q T y).soft (Q q T y).cost).mpr h
  · exact fun _ _ _ hy ↦ advance hq hy
  · rintro _ _ _ hy _ ⟨_, hw, hs⟩
    exact stay hq hy hw hs

theorem switching (N : ℕ) (hq : q ∈ Icc (0 : ℝ) 1) : Switching (Q 1) (Q q) step N 0 1 :=
  switching_iff_exists_common.mpr ⟨K, by simp [K], reference _, common _ hq⟩

theorem all_depths (N : ℕ) (hq : q ∈ Icc (0 : ℝ) 1) : Recursive (Q q) step N 0 1 :=
  (switching N hq).recursive_both.2

def refState (i : ℕ) : ℝ := if i = 0 then 1 else 0

/-- The unique applied input is initially zero, then forced to one at the boundary. -/
theorem saturated (i : ℕ) {w : Cmd} (hw : (Q 1 i (refState i)).IsOptimal w) :
    w.1 = 1 - refState i ∧ step i (refState i) w (refState (i + 1)) := by
  have hx : refState i ∈ K i := by
    by_cases hi : i = 0 <;> simp [hi, K, refState]
  have hu := forced (right_mem_Icc.mpr zero_le_one) hx hw
  rw [step, hu]
  by_cases hi : i = 0 <;> norm_num [hi, control, refState]

theorem distinct :
    ¬ Next (Q (1 / 2)) step 0 1 ⊆ Next (Q 1) step 0 1 := by
  intro h
  have hm : (1 / 4 : ℝ) ∈ Next (Q (1 / 2)) step 0 1 := by
    refine ⟨_, optimum (by norm_num [mem_Icc]) (by simp [K]), ?_⟩
    norm_num [step, best, control]
  obtain ⟨w, hw, hs⟩ := h hm
  have hu : w.1 = 0 := by simpa [refState] using (saturated 0 hw).1
  norm_num [step, hu] at hs

/-- Restricting to x = 0, the barrier itself forces the upper input bound.
The singleton state records only that boundary, and both targets retain the full box. -/
def edge (q : ℝ) (i : ℕ) (_ : Unit) := Q q i 0

def contact (i : ℕ) (_ : Unit) (w : Cmd) (_ : Unit) := step i 0 w 0

theorem upper {w : Cmd} (hw : (Q q i 0).Feasible w) : w.1 = 1 := by
  have hm : 0 ≤ w.1 - 1 + w.2.1 * 0 := hw.2.2.1
  exact le_antisymm hw.1.2 (by linarith)

theorem contact_of_feasible {w : Cmd} (hw : (Q q i 0).Feasible w) :
    contact i () w () := by simp [contact, step, upper hw]

theorem boundary (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) (i : ℕ) :
    CanAdvance (edge q) contact i () :=
  ⟨⟨_, optimum (i := 1) hq (show (0 : ℝ) ∈ K 1 by simp [K])⟩,
    fun _ hw ↦ ⟨(), contact_of_feasible hw.1⟩⟩

theorem includes {N : ℕ} (h : Recursive (edge 1) contact N 0 ())
    (hq : q ∈ Icc (0 : ℝ) 1) : Recursive (edge q) contact N 0 () := by
  apply h.of_next_subset
  · exact fun j _ hf ↦ ((Q 1 j 0).retarget_iff (Q q j 0).soft (Q q j 0).cost).mpr hf
  · exact fun j _ _ ↦ boundary q hq j
  · intro _ _ can _ _
    obtain ⟨w, hw⟩ := can.1
    exact ⟨w, hw, contact_of_feasible hw.1⟩

theorem via_forcing {N : ℕ} (h : Recursive (edge 1) contact N 0 ())
    (hq : q ∈ Icc (0 : ℝ) 1) : Recursive (edge q) contact N 0 () := by
  refine h.retarget_of_forced (fun j _ ↦ (Q q j 0).soft) (fun j _ ↦ (Q q j 0).cost)
    (fun _ _ _ _ _ hv hw ↦ (upper hv).trans (upper hw).symm) ?_
    (fun j _ _ ↦ (boundary q hq j).1)
  intro j _ v w he _ hs
  rwa [contact, step, ← he]

theorem edge_reference (N : ℕ) : Recursive (edge 1) contact N 0 () := by
  suffices ∀ i, Recursive (edge 1) contact N i () from this 0
  induction N with
  | zero =>
    intro j
    obtain ⟨w, hw⟩ := (boundary 1 (right_mem_Icc.mpr zero_le_one) j).1
    exact ⟨w, hw.1⟩
  | succ N ih =>
    intro j
    exact recursive_succ_iff_next.mpr
      ⟨boundary 1 (right_mem_Icc.mpr zero_le_one) j, fun _ _ ↦ ih _⟩

example (N : ℕ) : Recursive (edge (1 / 2)) contact N 0 () :=
  includes (edge_reference N) (by norm_num [mem_Icc])

example (N : ℕ) : Recursive (edge (1 / 2)) contact N 0 () :=
  via_forcing (edge_reference N) (by norm_num [mem_Icc])

end

end IntegralDemo.PACBFRetarget
