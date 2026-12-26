module

public import Examples.PACBFHoldData
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Physical flow at the initial upper force limit in §6.2.3

The speed estimates for the backup policy cover a smaller force interval.
Here the state is fixed initially and the force is held at 6474.6 N.
The same two disturbance paths drive the clipped and physical equations.
-/

open Set SafeAutonomyCBF
open Examples.ACCResistance (table Model)
open Examples.PACBFNoise
open Examples.PACBFForce (start)

namespace Examples.PACBFHold

@[expose] public noncomputable section

private theorem line (c m t : ℝ) :
    HasDerivAt (fun s ↦ c + m * s) m t := by
  simpa only [mul_one] using ((hasDerivAt_id' t).const_mul m).const_add c

private theorem right_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : ℝ → E} {a : E} {s : ℝ} (hs : s ∈ Ico (0 : ℝ) (1 / 10))
    (h : HasDerivWithinAt y a (Icc (0 : ℝ) (1 / 10)) s) :
    HasDerivWithinAt y a (Ici s) s :=
  h.mono_of_mem_nhdsWithin
    (Filter.mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc hs.1 le_rfl))

/-- Only the derivative at contact with either affine boundary is needed. -/
private theorem sandwich {y g : ℝ → ℝ} {x L U : ℝ} (h₀ : y 0 = x)
    (h : ∀ t ∈ Icc (0 : ℝ) (1 / 10), HasDerivWithinAt y (g t) (Icc (0 : ℝ) (1 / 10)) t)
    (hl : ∀ s ∈ Ico (0 : ℝ) (1 / 10), y s = x + L * s → L < g s)
    (hu : ∀ s ∈ Ico (0 : ℝ) (1 / 10), y s = x + U * s → g s < U)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 10)) :
    x + L * t ≤ y t ∧ y t ≤ x + U * t := by
  have hc : ContinuousOn y (Icc (0 : ℝ) (1 / 10)) := fun s hs ↦ (h s hs).continuousWithinAt
  have hr (s : ℝ) (hs : s ∈ Ico (0 : ℝ) (1 / 10)) :=
    right_deriv hs (h s (Ico_subset_Icc_self hs))
  constructor
  · have hn : -y t ≤ -x + -L * t := by
      refine image_le_of_deriv_right_lt_deriv_boundary hc.neg (fun s hs ↦ (hr s hs).neg)
        (by simp [h₀]) (line (-x) (-L)) ?_ ht
      intro s hs he
      change -y s = _ at he
      exact neg_lt_neg (hl s hs (by linarith))
    linarith
  · exact image_le_of_deriv_right_lt_deriv_boundary hc hr (by simp [h₀]) (line x U) hu ht

private theorem speed_comparison {ω : Noise} {f g : ℝ → ℝ × ℝ}
    (h₀ : f 0 = start) (hd : ∀ t ∈ Icc (0 : ℝ) (1 / 10),
      HasDerivWithinAt f (g t) (Icc (0 : ℝ) (1 / 10)) t)
    (hag : ∀ t ∈ Icc (0 : ℝ) (1 / 10), (f t).1 ∈ Icc (20 : ℝ) 21 →
      (g t).1 = table.acceleration (f t).1 uStar + ω.e t)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 10)) :
    20 ≤ (f t).1 ∧ (f t).1 ≤ 20 + 43 / 10 * t := by
  have ha (s : ℝ) (hs : s ∈ Ico (0 : ℝ) (1 / 10)) (hv : (f s).1 ∈ Icc (20 : ℝ) 21) :
      0 < (g s).1 ∧ (g s).1 < 43 / 10 := by
    rw [hag s (Ico_subset_Icc_self hs) hv, Model.acceleration,
      ← table.moving_eq (by linarith [hv.1] : 0 < (f s).1)]
    have he := ω.he s (Ico_subset_Icc_self hs)
    have hv₁ : 20 ^ 2 ≤ (f s).1 ^ 2 := pow_le_pow_left₀ (by norm_num) hv.1 2
    have hv₂ : (f s).1 ^ 2 ≤ 21 ^ 2 := pow_le_pow_left₀ (by linarith [hv.1]) hv.2 2
    simp only [Model.movingResistance, table, uStar]
    constructor <;> linarith [hv.1, hv.2, he.1, he.2]
  have hv (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (1 / 10)) :
      HasDerivWithinAt (fun r ↦ (f r).1) (g s).1 (Icc (0 : ℝ) (1 / 10)) s :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := f s)).comp_hasDerivWithinAt s (hd s hs)
  have hb := sandwich (y := fun s ↦ (f s).1) (g := fun s ↦ (g s).1)
    (x := 20) (L := 0) (U := 43 / 10) (by rw [h₀]; rfl) hv
    (fun s hs he ↦ (ha s hs (by constructor <;> linarith)).1)
    (fun s hs he ↦ (ha s hs (by constructor <;> linarith [hs.1, hs.2])).2) t ht
  simpa only [zero_mul, add_zero] using hb

variable {ω : Noise} {f : ℝ → ℝ × ℝ}

theorem speed_on (hf : Sol ω start uStar f) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 10)) :
    20 ≤ (f t).1 ∧ (f t).1 ≤ 20 + 43 / 10 * t :=
  speed_comparison (ω := ω) (g := fun s ↦
    (table.acceleration (f s).1 uStar + ω.e s, table.vp - (f s).1 + ω.w s)) hf.1 hf.2
    (fun _ _ _ ↦ rfl) t ht

theorem distance_on (hf : Sol ω start uStar f) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 10)) :
    100 - 9 * t ≤ (f t).2 ∧ (f t).2 ≤ 100 := by
  let g := fun s ↦ table.vp - (f s).1 + ω.w s
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (1 / 10)) :
      HasDerivWithinAt (fun r ↦ (f r).2) (g s) (Icc (0 : ℝ) (1 / 10)) s :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := f s)).comp_hasDerivWithinAt s (hf.2 s hs)
  have ha (s : ℝ) (hs : s ∈ Ico (0 : ℝ) (1 / 10)) : -9 < g s ∧ g s < 0 := by
    have hv := speed_on hf s (Ico_subset_Icc_self hs)
    have hw := ω.hw s (Ico_subset_Icc_self hs)
    simp only [g, table]
    constructor <;> linarith [hv.1, hv.2, hw.1, hw.2, hs.2]
  have hb := sandwich (y := fun s ↦ (f s).2) (g := g) (x := 100) (L := -9) (U := 0)
    (by rw [hf.1]; rfl) hd (fun s hs _ ↦ (ha s hs).1) (fun s hs _ ↦ (ha s hs).2) t ht
  simpa only [neg_mul, sub_eq_add_neg, zero_mul, add_zero] using hb

theorem acceleration_on (hf : Sol ω start uStar f) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) (1 / 10)) : table.acceleration (f t).1 uStar ≤ aStar := by
  have hv := (speed_on hf t ht).1
  have hv₂ : 20 ^ 2 ≤ (f t).1 ^ 2 := pow_le_pow_left₀ (by norm_num) hv 2
  rw [Model.acceleration, ← table.moving_eq (by linarith : 0 < (f t).1)]
  simp only [Model.movingResistance, table, aStar]
  linarith

private def drift (v : ℝ) := ((uStar - table.movingResistance v) / table.mass, table.vp - v)

private def clipped (ω : Noise) (z : ℝ × ℝ × ℝ) :=
  drift (projIcc 20 21 (by norm_num) z.2.1) + (ω.e z.1, ω.w z.1)

private theorem lipschitz_clipped (ω : Noise) :
    ∃ K, ∀ t : ℝ, LipschitzWith K (fun x ↦ clipped ω (t, x)) := by
  have hg : ContDiff ℝ 1 drift := by
    unfold drift Model.movingResistance
    simp only [div_eq_mul_inv]
    fun_prop
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc (a := (20 : ℝ)) (b := 21)) hg.locallyLipschitz.locallyLipschitzOn
  exact ⟨_, fun t ↦ (hK.to_restrict.comp
    ((LipschitzWith.projIcc (by norm_num : (20 : ℝ) ≤ 21)).comp
      LipschitzWith.prod_fst)).add (LipschitzWith.const (ω.e t, ω.w t))⟩

private theorem clipped_eq (ω : Noise) (t : ℝ) {x : ℝ × ℝ} (hx : x.1 ∈ Icc (20 : ℝ) 21) :
    clipped ω (t, x) = (table.acceleration x.1 uStar + ω.e t, table.vp - x.1 + ω.w t) := by
  change drift (projIcc 20 21 (by norm_num) x.1) + _ = _
  rw [projIcc_of_mem _ hx]
  dsimp only [drift, Model.acceleration]
  rw [table.moving_eq (by linarith [hx.1] : 0 < x.1)]
  rfl

theorem exists_flow (ω : Noise) : ∃ f, Sol ω start uStar f := by
  obtain ⟨K, hK⟩ := lipschitz_clipped ω
  have hc : IsForwardCompleteFrom (clipped ω) 0 :=
    isForwardCompleteFrom_of_lipschitz (fun t _ ↦ hK t)
      (fun z ↦ ((continuous_const (y := drift (projIcc 20 21 (by norm_num) z.1))).add
        (ω.ce.prodMk ω.cw)).continuousOn)
  obtain ⟨f, hf, h₀⟩ := hc start
  have hd : IsSolutionOn (clipped ω) f (Icc (0 : ℝ) (1 / 10)) :=
    IsSolutionOn.mono (T := Ici 0) hf Icc_subset_Ici_self
  refine ⟨f, h₀, fun t ht ↦ ?_⟩
  have hb := speed_comparison (ω := ω) (g := fun s ↦ clipped ω (s, f s)) h₀ hd
    (fun s _ h ↦ congrArg Prod.fst (clipped_eq ω s h)) t ht
  rw [← clipped_eq ω t (x := f t) ⟨hb.1, by linarith [hb.2, ht.2]⟩]
  exact hd t ht

/-- For a fixed noise path only the values on this hold are determined. -/
theorem unique_flow {g : ℝ → ℝ × ℝ} (hf : Sol ω start uStar f) (hg : Sol ω start uStar g) :
    EqOn f g (Icc (0 : ℝ) (1 / 10)) := by
  obtain ⟨K, hK⟩ := lipschitz_clipped ω
  have hd {y : ℝ → ℝ × ℝ} (hy : Sol ω start uStar y) (t : ℝ) (ht : t ∈ Ico (0 : ℝ) (1 / 10)) :
      HasDerivWithinAt y (clipped ω (t, y t)) (Ici t) t := by
    have hi := Ico_subset_Icc_self ht
    have hb := speed_on hy t hi
    rw [clipped_eq ω t (x := y t) ⟨hb.1, by linarith [hb.2, hi.2]⟩]
    exact right_deriv ht (hy.2 t hi)
  exact ODE_solution_unique_of_mem_Icc_right (v := fun t x ↦ clipped ω (t, x))
    (s := fun _ ↦ univ) (fun t _ ↦ (hK t).lipschitzOnWith)
    (fun t ht ↦ (hf.2 t ht).continuousWithinAt) (hd hf) (fun _ _ ↦ mem_univ _)
    (fun t ht ↦ (hg.2 t ht).continuousWithinAt) (hd hg) (fun _ _ ↦ mem_univ _)
    (hf.1.trans hg.1.symm)

end

end Examples.PACBFHold
