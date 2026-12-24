module

public import Examples.ACCTable
public import ILeanSafeAutonomyCBF.Dynamics.GlobalExistence
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# One physical hold with two bounded disturbances in Section 6.2.3

Time is local to a 0.1 s hold. The acceleration disturbance enters v'
and the relative-speed disturbance enters z'. The result is pathwise:
every continuous pair within the stated bounds admits a solution, and all
such solutions satisfy the same speed bounds. No distribution is assumed.
-/

open Set SafeAutonomyCBF
open Examples.ACCResistance (table Model)

namespace Examples.PACBFNoise

@[expose] public noncomputable section

structure Noise where
  w : ℝ → ℝ
  e : ℝ → ℝ
  cw : Continuous w
  ce : Continuous e
  hw : ∀ t ∈ Icc (0 : ℝ) (1 / 10), w t ∈ Icc (-2) 2
  he : ∀ t ∈ Icc (0 : ℝ) (1 / 10), e t ∈ Icc (-(9 / 20)) (9 / 20)

def Sol (ω : Noise) (x : ℝ × ℝ) (u : ℝ) (f : ℝ → ℝ × ℝ) : Prop :=
  f 0 = x ∧ ∀ t ∈ Icc (0 : ℝ) (1 / 10),
    HasDerivWithinAt f (table.acceleration (f t).1 u + ω.e t, table.vp - (f t).1 + ω.w t)
      (Icc (0 : ℝ) (1 / 10)) t

private theorem line (c m t : ℝ) :
    HasDerivAt (fun s ↦ c + m * s) m t := by
  simpa only [mul_one] using ((hasDerivAt_id' t).const_mul m).const_add c

private theorem acceleration_bounds {v e : ℝ} (u : ℝ) (hv : v ∈ Icc (1 : ℝ) 21)
    (he : e ∈ Icc (-(9 / 20)) (9 / 20)) :
    u / 1650 - 3 / 5 < table.acceleration v u + e ∧
      table.acceleration v u + e < u / 1650 + 1 / 2 := by
  rw [Model.acceleration, ← table.moving_eq (by linarith [hv.1] : 0 < v)]
  have he₁ := he.1
  have he₂ := he.2
  have hv₂ : v ^ 2 ≤ 21 ^ 2 := pow_le_pow_left₀ (by linarith [hv.1]) hv.2 2
  simp only [Model.movingResistance, table]
  constructor <;> linarith [hv.1, hv.2, sq_nonneg v]

private theorem fence {x u t : ℝ} (hx : x ∈ Icc (3 : ℝ) 20) (hu : u ∈ Icc (-2475 : ℝ) 1650)
    (ht : t ∈ Icc (0 : ℝ) (1 / 10)) :
    1 ≤ x + (u / 1650 - 3 / 5) * t ∧ x + (u / 1650 + 1 / 2) * t ≤ 21 := by
  constructor
  · linarith [hx.1, ht.2, mul_le_mul_of_nonneg_right hu.1 ht.1]
  · linarith [hx.2, ht.2, mul_le_mul_of_nonneg_right hu.2 ht.1]

/-- Only values of the vector field at contact with a fence are needed. -/
private theorem comparison {ω : Noise} {x : ℝ × ℝ} {u : ℝ} {f g : ℝ → ℝ × ℝ}
    (h₀ : f 0 = x) (hd : ∀ t ∈ Icc (0 : ℝ) (1 / 10),
      HasDerivWithinAt f (g t) (Icc (0 : ℝ) (1 / 10)) t)
    (hag : ∀ t ∈ Icc (0 : ℝ) (1 / 10), (f t).1 ∈ Icc (1 : ℝ) 21 →
      (g t).1 = table.acceleration (f t).1 u + ω.e t)
    (hx : x.1 ∈ Icc (3 : ℝ) 20) (hu : u ∈ Icc (-2475 : ℝ) 1650)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 10)) :
    x.1 + (u / 1650 - 3 / 5) * t ≤ (f t).1 ∧ (f t).1 ≤ x.1 + (u / 1650 + 1 / 2) * t := by
  let v := fun s ↦ (f s).1
  let a := fun s ↦ (g s).1
  have hv (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (1 / 10)) :
      HasDerivWithinAt v (a s) (Icc (0 : ℝ) (1 / 10)) s :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := f s)).comp_hasDerivWithinAt s (hd s hs)
  have hc : ContinuousOn v (Icc (0 : ℝ) (1 / 10)) := fun s hs ↦ (hv s hs).continuousWithinAt
  have hr (s : ℝ) (hs : s ∈ Ico (0 : ℝ) (1 / 10)) :
      HasDerivWithinAt v (a s) (Ici s) s :=
    (hv s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc hs.1 le_rfl))
  have ha (s : ℝ) (hs : s ∈ Ico (0 : ℝ) (1 / 10)) (hl : v s ∈ Icc (1 : ℝ) 21) :
      u / 1650 - 3 / 5 < a s ∧ a s < u / 1650 + 1 / 2 := by
    have hs' := Ico_subset_Icc_self hs
    rw [show a s = _ from hag s hs' hl]
    exact acceleration_bounds u hl (ω.he s hs')
  constructor
  · have hn : -v t ≤ -x.1 + -(u / 1650 - 3 / 5) * t := by
      refine image_le_of_deriv_right_lt_deriv_boundary hc.neg (fun s hs ↦ (hr s hs).neg)
        (by simp [v, h₀]) (line (-x.1) (-(u / 1650 - 3 / 5))) ?_ ht
      intro s hs he
      change -v s = _ at he
      have h := fence hx hu (Ico_subset_Icc_self hs)
      have hb : v s ∈ Icc (1 : ℝ) 21 := by
        constructor <;> linarith [h.1, h.2, hs.1]
      exact neg_lt_neg (ha s hs hb).1
    change _ ≤ v t
    linarith
  · refine image_le_of_deriv_right_lt_deriv_boundary hc hr (by simp [v, h₀])
      (line x.1 (u / 1650 + 1 / 2)) ?_ ht
    intro s hs he
    have h := fence hx hu (Ico_subset_Icc_self hs)
    have hb : v s ∈ Icc (1 : ℝ) 21 := by
      constructor <;> linarith [h.1, h.2, hs.1]
    exact (ha s hs hb).2

theorem speed_bounds {ω : Noise} {x : ℝ × ℝ} {u : ℝ} {f : ℝ → ℝ × ℝ}
    (h : Sol ω x u f) (hx : x.1 ∈ Icc (3 : ℝ) 20) (hu : u ∈ Icc (-2475 : ℝ) 1650)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 10)) :
    x.1 + (u / 1650 - 3 / 5) * t ≤ (f t).1 ∧ (f t).1 ≤ x.1 + (u / 1650 + 1 / 2) * t :=
  comparison (ω := ω) (g := fun s ↦
    (table.acceleration (f s).1 u + ω.e s, table.vp - (f s).1 + ω.w s)) h.1 h.2
    (fun _ _ _ ↦ rfl) hx hu t ht

/-- Clip only the speed argument of the drift. Both disturbances stay
unchanged and do not alter the Lipschitz constant in the state. -/
theorem exists_sol (ω : Noise) (x : ℝ × ℝ) (u : ℝ) (hx : x.1 ∈ Icc (3 : ℝ) 20)
    (hu : u ∈ Icc (-2475 : ℝ) 1650) : ∃ f, Sol ω x u f := by
  let g (v : ℝ) := ((u - table.movingResistance v) / table.mass, table.vp - v)
  have hg : ContDiff ℝ 1 g := by
    unfold g Model.movingResistance
    simp only [div_eq_mul_inv]
    fun_prop
  have hl : (1 : ℝ) ≤ 21 := by norm_num
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc (a := (1 : ℝ)) (b := 21)) hg.locallyLipschitz.locallyLipschitzOn
  let F (z : ℝ × ℝ × ℝ) := g (projIcc 1 21 hl z.2.1) + (ω.e z.1, ω.w z.1)
  have hc : IsForwardCompleteFrom F 0 :=
    isForwardCompleteFrom_of_lipschitz
      (fun t _ ↦ (hK.to_restrict.comp ((LipschitzWith.projIcc hl).comp
        LipschitzWith.prod_fst)).add (LipschitzWith.const (ω.e t, ω.w t)))
      (fun z ↦ ((continuous_const (y := g (projIcc 1 21 hl z.1))).add
        (ω.ce.prodMk ω.cw)).continuousOn)
  obtain ⟨f, hf, h₀⟩ := hc x
  have hd : IsSolutionOn F f (Icc (0 : ℝ) (1 / 10)) :=
    IsSolutionOn.mono (T := Ici 0) hf Icc_subset_Ici_self
  have hag (t : ℝ) (ht : (f t).1 ∈ Icc (1 : ℝ) 21) :
      F (t, f t) = (table.acceleration (f t).1 u + ω.e t, table.vp - (f t).1 + ω.w t) := by
    change g (projIcc 1 21 hl (f t).1) + _ = _
    rw [projIcc_of_mem hl ht]
    dsimp only [g, Model.acceleration]
    rw [table.moving_eq (by linarith [ht.1] : 0 < (f t).1)]
    rfl
  refine ⟨f, h₀, fun t ht ↦ ?_⟩
  have hb := comparison (ω := ω) (g := fun s ↦ F (s, f s)) h₀ hd
    (fun s _ h ↦ congrArg Prod.fst (hag s h)) hx hu t ht
  have h := fence hx hu ht
  rw [← hag t ⟨h.1.trans hb.1, hb.2.trans h.2⟩]
  exact hd t ht

end

end Examples.PACBFNoise
