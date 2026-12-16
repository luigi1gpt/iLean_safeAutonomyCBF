module

public import Examples.ACCFeasibility
public import ILeanSafeAutonomyCBF.HOCBF.AlongSolution
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! # ACC safety with a prescribed bounded input along a solution

The comparison theorem applies on each finite segment. Its assumptions do
not require the control bound to be feasible at every point of the region.
For the quadratic case this retains the literal square below zero.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace Examples.ACC

@[expose] public noncomputable section

variable {vp lo hi δ p a d : ℝ} {k : ℝ × ℝ × ℝ → ℝ} {x : ℝ → ℝ × ℝ}

/-- A global chain in the sense of the existing library cannot use a
positive polynomial square for the unbounded distance margin. The interval
option cannot cover every gap, and the ray option would imply global Lipschitzness. -/
theorem quadratic_not_global_chain (hp : 0 < p) :
    ¬ (sys vp lo hi).HasHOCBFChain (output δ) (quadratic p) 2 a := by
  intro h
  rcases h.gain 0 (by decide) with ⟨r, _, _, hr⟩ | ⟨hk, _⟩
  · have hlt : r + δ - δ < r := hr a le_rfl (vp, r + δ)
    exact (lt_irrefl r) (by simpa only [add_sub_cancel_right] using hlt)
  · exact quadratic_not_lipschitzOn_ray hp hk.lipschitz

private theorem regular {α : ℕ → ℝ → ℝ} (hd : Differentiable ℝ (α 0))
    (i : ℕ) (hi' : i < 2) (t : ℝ) (z : ℝ × ℝ) :
    DifferentiableAt ℝ ((sys vp lo hi).hocbfPsi (output δ) α i) (t, z) := by
  have hb : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ gap δ q.2) (t, z) :=
    differentiableAt_snd.snd.sub_const δ
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact hb
  · rw [first]
    exact (differentiableAt_snd.fst.const_sub vp).add ((hd _).comp _ hb)

private theorem lower {α : ℕ → ℝ → ℝ} (i : ℕ) (hi' : i + 1 < 2) (t : ℝ) (z : ℝ × ℝ) :
    (sys vp lo hi).timeLieG ((sys vp lo hi).hocbfPsi (output δ) α i) (t, z) = 0 := by
  obtain rfl : i = 0 := by omega
  exact lieG_gap vp lo hi δ z

/-- The linear acceleration bound suffices from the two initial conditions. -/
theorem linear_mem_on (hp : 0 < p)
    (hx : IsSolutionOn ((sys vp lo hi).closedLoop k) x (Icc a d))
    (ha : x a ∈ (sys vp lo hi).hocbfRegion (output δ) (linear p) 2 a)
    (hu : ∀ t ∈ Icc a d, k (t, x t) ∈
      (sys vp lo hi).hocbfInputs (output δ) (linear p) 2 (t, x t)) :
    ∀ t ∈ Icc a d, x t ∈ (sys vp lo hi).hocbfRegion (output δ) (linear p) 2 t := by
  refine hocbf_mem_on_of_sign hx ha ?_ (fun i h t _ ↦ lower i h t _) ?_ hu
  · exact fun i h t _ ↦ regular (differentiable_id.const_mul p) i h t _
  · exact fun _ _ _ hr ↦ mul_nonpos_of_nonneg_of_nonpos hp.le hr.le

/-- Quadratic comparison does not use the false sign condition for negative
arguments. Positivity of the weight is needed for class K, not for this implication. -/
theorem quadratic_mem_on
    (hx : IsSolutionOn ((sys vp lo hi).closedLoop k) x (Icc a d))
    (ha : x a ∈ (sys vp lo hi).hocbfRegion (output δ) (quadratic p) 2 a)
    (hu : ∀ t ∈ Icc a d, k (t, x t) ∈
      (sys vp lo hi).hocbfInputs (output δ) (quadratic p) 2 (t, x t)) :
    ∀ t ∈ Icc a d, x t ∈ (sys vp lo hi).hocbfRegion (output δ) (quadratic p) 2 t := by
  refine hocbf_mem_on_quadratic (p := fun _ ↦ p) hx ha ?_ (fun i h t _ ↦ lower i h t _)
    (fun _ _ _ ↦ rfl) hu
  exact fun i h t _ ↦ regular ((differentiable_id.pow 2).const_mul p) i h t _

/-- Safety on an existing closed-loop trajectory with the linear gains. -/
theorem linear_safe (hp : 0 < p)
    (hx : IsSolutionFrom ((sys vp lo hi).closedLoop k) x a)
    (ha : x a ∈ (sys vp lo hi).hocbfRegion (output δ) (linear p) 2 a)
    (hu : ∀ s ≥ a, k (s, x s) ∈
      (sys vp lo hi).hocbfInputs (output δ) (linear p) 2 (s, x s)) :
    ∀ t ≥ a, x t ∈ (sys vp lo hi).hocbfRegion (output δ) (linear p) 2 t ∧
      δ ≤ (x t).2 := by
  intro t ht
  have hm := linear_mem_on hp (IsSolutionOn.mono (T := Ici a) hx Icc_subset_Ici_self)
    ha (fun s hs ↦ hu s hs.1) t (right_mem_Icc.mpr ht)
  exact ⟨hm, sub_nonneg.mp ((linear_region _ _ _ _ _ _ _).mp hm).1⟩

/-- Safety on an existing closed-loop trajectory with the quadratic gains. -/
theorem quadratic_safe
    (hx : IsSolutionFrom ((sys vp lo hi).closedLoop k) x a)
    (ha : x a ∈ (sys vp lo hi).hocbfRegion (output δ) (quadratic p) 2 a)
    (hu : ∀ s ≥ a, k (s, x s) ∈
      (sys vp lo hi).hocbfInputs (output δ) (quadratic p) 2 (s, x s)) :
    ∀ t ≥ a, x t ∈ (sys vp lo hi).hocbfRegion (output δ) (quadratic p) 2 t ∧
      δ ≤ (x t).2 := by
  intro t ht
  have hm := quadratic_mem_on (IsSolutionOn.mono (T := Ici a) hx Icc_subset_Ici_self)
    ha (fun s hs ↦ hu s hs.1) t (right_mem_Icc.mpr ht)
  exact ⟨hm, sub_nonneg.mp ((quadratic_region _ _ _ _ _ _ _).mp hm).1⟩

end

end Examples.ACC
