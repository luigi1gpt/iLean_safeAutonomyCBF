module

public import Examples.RACBFHoldData
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # First physical and auxiliary hold on the noisy road in §6.3.3

The physical bounds cover every force between the backup brake and the
initial optimum. The auxiliary acceleration is unrestricted. Existence
does not assume either terminal row or feasibility at the next sample.
-/

open Set SafeAutonomyCBF
open Examples.ACCResistance (table Model)
open Examples.PACBFForce (start)
open Examples.RACBFACC (Cmd)
open Examples.RACBFFull (Noise Sol)
open Examples.RACBFOptimalRun

namespace Examples.RACBFHold

@[expose] public noncomputable section

variable {ω : Noise} {z : Cmd} {f : ℝ → State}

private theorem line (c m t : ℝ) :
    HasDerivAt (fun s ↦ c + m * s) m t := by
  simpa only [mul_one] using ((hasDerivAt_id' t).const_mul m).const_add c

private theorem right_deriv {y : ℝ → ℝ} {a s : ℝ} (hs : s ∈ Ico (0 : ℝ) (1 / 10))
    (h : HasDerivWithinAt y a (Icc (0 : ℝ) (1 / 10)) s) :
    HasDerivWithinAt y a (Ici s) s :=
  h.mono_of_mem_nhdsWithin
    (Filter.mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc hs.1 le_rfl))

private theorem identify {y g d : ℝ → ℝ} (h₀ : y 0 = g 0)
    (hy : ∀ s ∈ Icc (0 : ℝ) (1 / 10), HasDerivWithinAt y (d s) (Icc (0 : ℝ) (1 / 10)) s)
    (hg : ∀ s, HasDerivAt g (d s) s) :
    ∀ s ∈ Icc (0 : ℝ) (1 / 10), y s = g s :=
  eq_of_has_deriv_right_eq (f' := d)
    (fun s hs ↦ right_deriv hs (hy s (Ico_subset_Icc_self hs)))
    (fun s _ ↦ (hg s).hasDerivWithinAt) (fun s hs ↦ (hy s hs).continuousWithinAt)
    (fun s _ ↦ (hg s).continuousAt.continuousWithinAt) h₀

/-- Every actual trajectory has the same auxiliary coordinates for
a given held command, even when an inequality fails during the hold. -/
theorem aux_on (hf : Flow init z ω f) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 10)) :
    (f t).2 = (3 + z.1.2 / 2 * t ^ 2, z.1.2 * t) := by
  have hq : ∀ s ∈ Icc (0 : ℝ) (1 / 10), (f s).2.2 = z.1.2 * s :=
    identify (y := fun s ↦ (f s).2.2) (g := fun s ↦ z.1.2 * s) (d := fun _ ↦ z.1.2)
      (by simp [hf.1, init]) (fun s hs ↦ (hf.2.2 s hs).2)
      (fun s ↦ by simpa only [mul_one] using (hasDerivAt_id' s).const_mul z.1.2)
  refine Prod.ext ?_ (hq t ht)
  refine identify (y := fun s ↦ (f s).2.1) (g := fun s ↦ 3 + z.1.2 / 2 * s ^ 2)
    (d := fun s ↦ z.1.2 * s) (by simp [hf.1, init]) ?_ ?_ t ht
  · intro s hs
    rw [← hq s hs]
    exact (hf.2.2 s hs).1
  · intro s
    convert! (((hasDerivAt_id' s).pow 2).const_mul (z.1.2 / 2)).const_add 3 using 1
    ring

/-- At both speed boundaries the clipped and physical vector fields agree. -/
private theorem speed_comparison {u : ℝ} {x g : ℝ → ℝ × ℝ}
    (hu : u ∈ Icc (-32373 / 10) uStar) (h₀ : x 0 = start)
    (hd : ∀ s ∈ Icc (0 : ℝ) (1 / 10), HasDerivWithinAt x (g s) (Icc (0 : ℝ) (1 / 10)) s)
    (hag : ∀ s ∈ Icc (0 : ℝ) (1 / 10), (x s).1 ∈ Icc (19 : ℝ) 20 →
      (g s).1 = table.acceleration (x s).1 u + ω.e s)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 10)) :
    20 - 3 * t ≤ (x t).1 ∧ (x t).1 ≤ 20 - 1 / 2 * t := by
  let v := fun s ↦ (x s).1
  let a := fun s ↦ (g s).1
  have hv (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (1 / 10)) :
      HasDerivWithinAt v (a s) (Icc (0 : ℝ) (1 / 10)) s :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := x s)).comp_hasDerivWithinAt s (hd s hs)
  have hc : ContinuousOn v (Icc (0 : ℝ) (1 / 10)) := fun s hs ↦ (hv s hs).continuousWithinAt
  have hr (s : ℝ) (hs : s ∈ Ico (0 : ℝ) (1 / 10)) :=
    right_deriv hs (hv s (Ico_subset_Icc_self hs))
  have ha (s : ℝ) (hs : s ∈ Ico (0 : ℝ) (1 / 10)) (hb : v s ∈ Icc (19 : ℝ) 20) :
      -3 < a s ∧ a s < -(1 / 2) := by
    have hi := Ico_subset_Icc_self hs
    have he := ω.he s hi
    have hp : 0 < v s := by linarith [hb.1]
    have hpow := pow_le_pow_left₀ hp.le hb.2 2
    rw [show a s = table.acceleration (v s) u + ω.e s from hag s hi hb,
      Model.acceleration, ← table.moving_eq hp]
    simp only [Model.movingResistance, table]
    have hu' := hu.2
    unfold uStar at hu'
    constructor <;> linarith [hb.1, hb.2, sq_nonneg (v s), hu.1, he.1, he.2]
  change 20 - 3 * t ≤ v t ∧ v t ≤ 20 - 1 / 2 * t
  constructor
  · have hn : -v t ≤ -20 + 3 * t := by
      refine image_le_of_deriv_right_lt_deriv_boundary hc.neg (fun s hs ↦ (hr s hs).neg)
        (by simp [v, h₀, start]) (line (-20) 3) ?_ ht
      intro s hs he
      change -v s = _ at he
      have hb : v s ∈ Icc (19 : ℝ) 20 := by constructor <;> linarith [hs.1, hs.2]
      linarith [(ha s hs hb).1]
    linarith
  · rw [sub_eq_add_neg, ← neg_mul]
    refine image_le_of_deriv_right_lt_deriv_boundary hc hr (by simp [v, h₀, start])
      (line 20 (-(1 / 2))) ?_ ht
    intro s hs he
    exact (ha s hs (by constructor <;> linarith [hs.1, hs.2])).2

theorem exists_flow (hu : z.1.1 ∈ Icc (-32373 / 10) uStar) (ω : Noise) :
    ∃ f, Flow init z ω f := by
  apply flow_exists
  let u := z.1.1
  let g (v : ℝ) := ((u - table.movingResistance v) / table.mass, table.vp - v)
  have hg : ContDiff ℝ 1 g := by
    unfold g Model.movingResistance
    simp only [div_eq_mul_inv]
    fun_prop
  have hl : (19 : ℝ) ≤ 20 := by norm_num
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc (a := (19 : ℝ)) (b := 20)) hg.locallyLipschitz.locallyLipschitzOn
  let F (w : ℝ × ℝ × ℝ) := g (projIcc 19 20 hl w.2.1) + (ω.e w.1, ω.w w.1)
  have hc : IsForwardCompleteFrom F 0 :=
    isForwardCompleteFrom_of_lipschitz
      (fun t _ ↦ (hK.to_restrict.comp ((LipschitzWith.projIcc hl).comp
        LipschitzWith.prod_fst)).add (LipschitzWith.const (ω.e t, ω.w t)))
      (fun x ↦ ((continuous_const (y := g (projIcc 19 20 hl x.1))).add
        (ω.ce.prodMk ω.cw)).continuousOn)
  obtain ⟨x, hx, h₀⟩ := hc start
  have hd : IsSolutionOn F x (Icc (0 : ℝ) (1 / 10)) :=
    IsSolutionOn.mono (T := Ici 0) hx Icc_subset_Ici_self
  have hag (s : ℝ) (hs : (x s).1 ∈ Icc (19 : ℝ) 20) :
      F (s, x s) = (table.acceleration (x s).1 u + ω.e s, table.vp - (x s).1 + ω.w s) := by
    change g (projIcc 19 20 hl (x s).1) + _ = _
    rw [projIcc_of_mem hl hs]
    dsimp only [g, Model.acceleration]
    rw [table.moving_eq (by linarith [hs.1] : 0 < (x s).1)]
    rfl
  refine ⟨x, h₀, fun s hs ↦ ?_⟩
  have hb := speed_comparison (ω := ω) (g := fun t ↦ F (t, x t)) hu h₀ hd
    (fun t _ h ↦ congrArg Prod.fst (hag t h)) s hs
  have hv : (x s).1 ∈ Icc (19 : ℝ) 20 := by
    constructor <;> linarith [hb.1, hb.2, hs.1, hs.2]
  rw [← hag s hv]
  exact hd s hs

theorem speed_on (hu : z.1.1 ∈ Icc (-32373 / 10) uStar) (hf : Flow init z ω f)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 10)) :
    20 - 3 * t ≤ (f t).1.1 ∧ (f t).1.1 ≤ 20 - 1 / 2 * t :=
  speed_comparison (ω := ω) (x := fun s ↦ (f s).1) (g := fun s ↦
    (table.acceleration (f s).1.1 z.1.1 + ω.e s, table.vp - (f s).1.1 + ω.w s))
    hu hf.2.1.1 hf.2.1.2 (fun _ _ _ ↦ rfl) t ht

theorem distance_on (hu : z.1.1 ∈ Icc (-32373 / 10) uStar) (hf : Flow init z ω f)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 10)) :
    100 - 1011 / 100 * t ≤ (f t).1.2 ∧ (f t).1.2 ≤ 100 := by
  let d := Prod.snd ∘ (fun s ↦ (f s).1)
  let g := fun s ↦ table.vp - (f s).1.1 + ω.w s
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (1 / 10)) :
      HasDerivWithinAt d (g s) (Icc (0 : ℝ) (1 / 10)) s :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := (f s).1)).comp_hasDerivWithinAt s (hf.2.1.2 s hs)
  have hc : ContinuousOn d (Icc (0 : ℝ) (1 / 10)) := fun s hs ↦ (hd s hs).continuousWithinAt
  have hr (s : ℝ) (hs : s ∈ Ico (0 : ℝ) (1 / 10)) :=
    right_deriv hs (hd s (Ico_subset_Icc_self hs))
  have ha (s : ℝ) (hs : s ∈ Ico (0 : ℝ) (1 / 10)) : -(1011 / 100) ≤ g s ∧ g s < 0 := by
    have hi := Ico_subset_Icc_self hs
    have hv := speed_on hu hf s hi
    have hw := ω.hw s hi
    simp only [g, table]
    constructor <;> linarith [hv.1, hv.2, hw.1, hw.2, hs.1, hs.2]
  change 100 - 1011 / 100 * t ≤ d t ∧ d t ≤ 100
  constructor
  · have hn : -d t ≤ -100 + 1011 / 100 * t := by
      refine image_le_of_deriv_right_le_deriv_boundary hc.neg (fun s hs ↦ (hr s hs).neg)
        (by simp [d, Function.comp, hf.1, init, start]) ?_
        (fun s _ ↦ (line (-100) (1011 / 100) s).hasDerivWithinAt) ?_ ht
      · exact fun s _ ↦ (line _ _ s).continuousAt.continuousWithinAt
      · intro s hs
        linarith [(ha s hs).1]
    linarith
  · have hn : d t ≤ 100 + 0 * t :=
      image_le_of_deriv_right_lt_deriv_boundary hc hr (by simp [d, hf.1, init, start])
        (line 100 0) (fun s hs _ ↦ (ha s hs).2) ht
    linarith

end

end Examples.RACBFHold
