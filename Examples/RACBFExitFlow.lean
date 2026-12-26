module

public import Examples.RACBFOptimalRun
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Full-amplitude disturbance and a short braking hold in §6.3.3

The same constant disturbance works for the entire initial force interval.
Comparison at the two speed boundaries applies both to a clipped field
used for existence and to every solution of the original equations.
-/

open Set SafeAutonomyCBF
open Examples.ACC (gap)
open Examples.ACCResistance (table Model)
open Examples.RACBFFull (Noise Sol)
open Examples.RACBFOptimalRun (State)

namespace Examples.RACBFExit

@[expose] public noncomputable section

def storm : Noise where
  w _ := -4
  e _ := 9 / 10
  cw := continuous_const
  ce := continuous_const
  hw _ _ := by norm_num
  he _ _ := by norm_num

def start : State := ((25, 13965 / 100), 3, 0)

def ForceOK (u : ℝ) : Prop := u ∈ Icc (-3722895 / 1000) (-372023 / 100)

private theorem line (c m t : ℝ) :
    HasDerivAt (fun s ↦ c + m * s) m t := by
  simpa only [mul_one] using ((hasDerivAt_id' t).const_mul m).const_add c

private theorem right_deriv {y : ℝ → ℝ} {a s : ℝ} (hs : s ∈ Ico (0 : ℝ) (1 / 10))
    (h : HasDerivWithinAt y a (Icc (0 : ℝ) (1 / 10)) s) :
    HasDerivWithinAt y a (Ici s) s :=
  h.mono_of_mem_nhdsWithin
    (Filter.mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc hs.1 le_rfl))

private theorem accel {u v : ℝ} (hu : ForceOK u) (hv : v ∈ Icc (2484 / 100 : ℝ) 25) :
    table.acceleration v u + 9 / 10 ∈ Ioo (-1527 / 1000) (-152 / 100) := by
  have hp : 0 < v := by linarith [hv.1]
  rw [Model.acceleration, ← table.moving_eq hp]
  simp only [Model.movingResistance, table]
  constructor
  · linarith only [hu.1, hv.2, pow_le_pow_left₀ hp.le hv.2 2]
  · linarith only [hu.2, hv.1, pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2484 / 100) hv.1 2]

private theorem speed {u : ℝ} {x g : ℝ → ℝ × ℝ}
    (hu : ForceOK u) (h₀ : x 0 = start.1)
    (hd : ∀ s ∈ Icc (0 : ℝ) (1 / 10), HasDerivWithinAt x (g s) (Icc (0 : ℝ) (1 / 10)) s)
    (hag : ∀ s ∈ Icc (0 : ℝ) (1 / 10), (x s).1 ∈ Icc (2484 / 100 : ℝ) 25 →
      (g s).1 = table.acceleration (x s).1 u + 9 / 10)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 10)) :
    (x t).1 ∈ Icc (2484 / 100 : ℝ) 25 := by
  let v := fun s ↦ (x s).1
  let a := fun s ↦ (g s).1
  have hv (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (1 / 10)) :
      HasDerivWithinAt v (a s) (Icc (0 : ℝ) (1 / 10)) s :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := x s)).comp_hasDerivWithinAt s (hd s hs)
  have hc : ContinuousOn v (Icc (0 : ℝ) (1 / 10)) := fun s hs ↦ (hv s hs).continuousWithinAt
  have hr (s : ℝ) (hs : s ∈ Ico (0 : ℝ) (1 / 10)) :=
    right_deriv hs (hv s (Ico_subset_Icc_self hs))
  have ha (s : ℝ) (hs : s ∈ Ico (0 : ℝ) (1 / 10)) (hb : v s ∈ Icc (2484 / 100 : ℝ) 25) :
      a s ∈ Ioo (-1527 / 1000) (-152 / 100) := by
    rw [show a s = table.acceleration (v s) u + 9 / 10 from hag s (Ico_subset_Icc_self hs) hb]
    exact accel hu hb
  change v t ∈ Icc (2484 / 100 : ℝ) 25
  constructor
  · have hn : -v t ≤ -25 + 1527 / 1000 * t := by
      refine image_le_of_deriv_right_lt_deriv_boundary hc.neg (fun s hs ↦ (hr s hs).neg)
        (by simp [v, h₀, start]) (line (-25) (1527 / 1000)) ?_ ht
      intro s hs he
      change -v s = _ at he
      have hb : v s ∈ Icc (2484 / 100 : ℝ) 25 := by constructor <;> linarith [hs.1, hs.2]
      linarith [(ha s hs hb).1]
    linarith [ht.2]
  · have hn : v t ≤ 25 + (-152 / 100) * t := by
      refine image_le_of_deriv_right_lt_deriv_boundary hc hr (by simp [v, h₀, start])
        (line 25 (-152 / 100)) ?_ ht
      intro s hs he
      exact (ha s hs (by constructor <;> linarith [hs.1, hs.2])).2
    linarith [ht.1]

/-- Clip the smooth field only for the global existence argument. The
resulting solution stays on the original field throughout the hold. -/
theorem exists_sol {u : ℝ} (hu : ForceOK u) : ∃ g, Sol storm start.1 u g := by
  let g (v : ℝ) := ((u - table.movingResistance v) / table.mass + 9 / 10, table.vp - v - 4)
  have hg : ContDiff ℝ 1 g := by
    unfold g Model.movingResistance
    simp only [div_eq_mul_inv]
    fun_prop
  have hl : (2484 / 100 : ℝ) ≤ 25 := by norm_num
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc (a := (2484 / 100 : ℝ)) (b := 25)) hg.locallyLipschitz.locallyLipschitzOn
  let F (w : ℝ × ℝ × ℝ) := g (projIcc (2484 / 100) 25 hl w.2.1)
  have hc : IsForwardCompleteFrom F 0 :=
    isForwardCompleteFrom_of_lipschitz
      (fun _ _ ↦ hK.to_restrict.comp ((LipschitzWith.projIcc hl).comp LipschitzWith.prod_fst))
      (fun x ↦ (continuous_const (y := g (projIcc (2484 / 100) 25 hl x.1))).continuousOn)
  obtain ⟨x, hx, h₀⟩ := hc start.1
  have hd : IsSolutionOn F x (Icc (0 : ℝ) (1 / 10)) :=
    IsSolutionOn.mono (T := Ici 0) hx Icc_subset_Ici_self
  have hag (s : ℝ) (hs : (x s).1 ∈ Icc (2484 / 100 : ℝ) 25) :
      F (s, x s) = (table.acceleration (x s).1 u + storm.e s, table.vp - (x s).1 + storm.w s) := by
    change g (projIcc (2484 / 100) 25 hl (x s).1) = _
    rw [projIcc_of_mem hl hs]
    dsimp only [g, Model.acceleration]
    rw [table.moving_eq (by linarith [hs.1] : 0 < (x s).1)]
    rfl
  refine ⟨x, h₀, fun s hs ↦ ?_⟩
  have hv := speed (g := fun t ↦ F (t, x t)) hu h₀ hd
    (fun t _ h ↦ congrArg Prod.fst (hag t h)) s hs
  rw [← hag s hv]
  exact hd s hs

/-- Uniform estimates on every physical solution for each admissible
initial force, independently of the auxiliary command. -/
theorem physical {u : ℝ} {g : ℝ → ℝ × ℝ} (hu : ForceOK u) (hf : Sol storm start.1 u g)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 10)) :
    (g t).1 ∈ Icc (2484 / 100 : ℝ) 25 ∧
    table.acceleration (g t).1 u + 9 / 10 ∈ Icc (-1527 / 1000) (-152 / 100) ∧
    128 ≤ gap table.l₀ (g t) := by
  have hv := speed (g := fun s ↦
    (table.acceleration (g s).1 u + storm.e s, table.vp - (g s).1 + storm.w s))
    hu hf.1 hf.2 (fun _ _ _ ↦ rfl)
  refine ⟨hv t ht, Ioo_subset_Icc_self (accel hu (hv t ht)), ?_⟩
  let z := Prod.snd ∘ g
  let d := fun s ↦ table.vp - (g s).1 + storm.w s
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (1 / 10)) :
      HasDerivWithinAt z (d s) (Icc (0 : ℝ) (1 / 10)) s :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := g s)).comp_hasDerivWithinAt s (hf.2 s hs)
  have hc : ContinuousOn z (Icc (0 : ℝ) (1 / 10)) := fun s hs ↦ (hd s hs).continuousWithinAt
  have hr (s : ℝ) (hs : s ∈ Ico (0 : ℝ) (1 / 10)) :=
    right_deriv hs (hd s (Ico_subset_Icc_self hs))
  have hn : -z t ≤ -13965 / 100 + 16 * t := by
    refine image_le_of_deriv_right_lt_deriv_boundary hc.neg (fun s hs ↦ (hr s hs).neg)
      (by simp [z, hf.1, start, neg_div]) (line (-13965 / 100) 16) ?_ ht
    intro s hs _
    simp only [d, table, storm]
    linarith [(hv s (Ico_subset_Icc_self hs)).2]
  change 128 ≤ z t - 10
  linarith [ht.2]

end

end Examples.RACBFExit
