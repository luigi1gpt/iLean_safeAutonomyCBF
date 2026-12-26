module

public import Examples.PACBFSACCDomain
public import Examples.PACBFActivationGain
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Example 6.2 with a freely chosen first main gain

Counterexample 129 keeps the identity gains fixed. On the same SACC system,
the derivative of the first gain at zero determines whether the original
supremum condition holds even at negative values of the dynamic penalty.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.PACBF
open Examples.ACC (sys gap rel degree)
open Examples.SingleIntegrator (integrator id_classKOn)
open Examples.PACBFSACCDomain (State D aux_certificate decisions_iff)
open Examples.PACBFActivation (gain gain_classK gain_smooth gain_deriv)

namespace Examples.PACBFSACCAlternative

@[expose] public noncomputable section

variable (vp lo hi δ : ℝ) (g : ℝ → ℝ)

/-- Keep the physical and penalty outputs and both other gains fixed. -/
def data : Data (ℝ × ℝ) ℝ := { D δ with α := fun j ↦ if j = 0 then g else id }

local notation "S" => sys vp lo hi
local notation "W" => data δ g

theorem first : psi S integrator W 1 = fun y ↦ rel vp y.1 + y.2 * g (gap δ y.1) := by
  funext y
  change (joint S integrator).lieF (fun a ↦ a.1.2 - δ) y + y.2 * g (gap δ y.1) = _
  rw [lieF, fderiv_sub_const]
  erw [(hasFDerivAt_fst (𝕜 := ℝ) (p := y)).snd.fderiv]
  simp [joint, augment, sys, rel]

theorem exact_value (hg : ContDiff ℝ 1 g) (y : State) (r : ℝ) (w : ℝ × ℝ) :
    value S integrator W y r w = -w.1 + w.2 * g (gap δ y.1) +
      y.2 * deriv g (gap δ y.1) * rel vp y.1 + r * (rel vp y.1 + y.2 * g (gap δ y.1)) := by
  have h := hasFDerivAt_fst (𝕜 := ℝ) (p := y)
  have dg := ((hg.differentiable one_ne_zero) (gap δ y.1)).hasDerivAt
  have dh := (h.fst.const_sub vp).add
    (hasFDerivAt_snd.mul (dg.comp_hasFDerivAt y (h.snd.sub_const δ)))
  change (joint S integrator).lieF (psi S integrator W 1) y +
    (joint S integrator).lieG (psi S integrator W 1) y w + r * psi S integrator W 1 y = _
  rw [first, lieF, lieG]
  unfold rel gap
  erw [dh.fderiv]
  simp [joint, augment, sys, integrator, gap]
  ring

/-- If the derivative does not vanish, a penalty can be chosen at zero gap
so every admissible command has residual at most −1 for terminal weight zero. -/
theorem flat_of_certificate (hk : ClassKOn g (Ici 0)) (hg : ContDiff ℝ 1 g)
    (h : IsPACBFWith S integrator W (value S integrator W) 0) : deriv g 0 = 0 := by
  by_contra hd
  let p := (lo - 1) / deriv g 0
  let y : State := ((vp - 1, δ), p)
  have hb : gap δ y.1 = 0 := sub_self _
  have hs : rel vp y.1 = 1 := by simp [rel, y]
  have hy : y ∈ region S integrator W := by
    intro j hj
    change j < 2 at hj
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact hb.ge
    · rw [first]
      simp [hb, hs, hk.zero]
  have hm : y.2 * deriv g 0 = lo - 1 := div_mul_cancel₀ _ hd
  have hneg : (0 : EReal) ≤ ((-1 : ℝ) : EReal) := by
    refine (h.sup_nonneg 0 le_rfl y hy 0 le_rfl).trans (iSup_le fun w ↦ ?_)
    have hu : lo ≤ w.val.1 := w.property.1.1
    apply EReal.coe_le_coe_iff.mpr
    rw [exact_value vp lo hi δ g hg, hb, hs, hk.zero, hm]
    linarith
  exact (by norm_num : ¬(0 : ℝ) ≤ -1) (EReal.coe_nonneg.mp hneg)

/-- On the interior a sufficiently large auxiliary input suffices.
At zero gap a flat gain cancels the term containing the unrestricted penalty. -/
theorem witness (hbox : lo ≤ hi) (hlo : lo ≤ 0)
    (hk : ClassKOn g (Ici 0)) (hg : ContDiff ℝ 1 g) (hd : deriv g 0 = 0)
    (t : ℝ) (y : State) (hy : y ∈ region S integrator W) (r : ℝ) (hr : 0 ≤ r) :
    ∃ ν, (lo, ν) ∈ inputs S integrator W (value S integrator W) t y r := by
  have hb : 0 ≤ gap δ y.1 := hy 0 (by change 0 < 2; decide)
  have hs := hy 1 (by change 1 < 2; decide)
  simp only [first] at hs
  have aux (ν : ℝ) (hν : -y.2 ≤ ν) : (lo, ν) ∈ decisions S integrator W t y.2 := by
    exact (decisions_iff vp lo hi δ t y.2 (lo, ν)).mpr
      ⟨left_mem_Icc.mpr hbox, neg_le_iff_add_nonneg.mp hν⟩
  rcases hb.eq_or_lt with hz | hp
  · refine ⟨-y.2, aux _ le_rfl, ?_⟩
    rw [exact_value vp lo hi δ g hg, ← hz, hk.zero, hd]
    rw [← hz, hk.zero] at hs
    dsimp only
    linarith [mul_nonneg hr hs]
  · have hpos : 0 < g (gap δ y.1) := by
      simpa only [hk.zero] using hk.increasing (mem_Ici.mpr le_rfl) (mem_Ici.mpr hb) hp
    let a := (lo - y.2 * deriv g (gap δ y.1) * rel vp y.1) / g (gap δ y.1)
    let ν := max (-y.2) a
    have hl : a ≤ ν := le_max_right _ _
    have hm := (div_le_iff₀ hpos).mp hl
    refine ⟨ν, aux _ (le_max_left _ _), ?_⟩
    rw [exact_value vp lo hi δ g hg]
    dsimp only
    linarith [mul_nonneg hr hs]

/-- In this gain family the wide certificate is equivalent to a flat first gain. -/
theorem certificate_iff (hbox : lo ≤ hi) (hlo : lo ≤ 0)
    (hk : ClassKOn g (Ici 0)) (hg : ContDiff ℝ 1 g) :
    IsPACBFWith S integrator W (value S integrator W) 0 ↔ deriv g 0 = 0 := by
  refine ⟨flat_of_certificate vp lo hi δ g hk hg, fun hd ↦ ?_⟩
  refine ⟨degree vp lo hi δ, ?_, ?_, ?_, ?_⟩
  · intro j hj
    change j + 1 < 2 at hj
    obtain rfl : j = 0 := by omega
    exact aux_certificate
  · intro j hj
    change j < 2 at hj
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact hk
    · exact id_classKOn _
  · intro j hj
    change j + 1 < 2 at hj
    obtain rfl : j = 0 := by omega
    exact hg.contDiffOn
  · intro t _ y hy r hr
    obtain ⟨ν, hν⟩ := witness vp lo hi δ g hbox hlo hk hg hd t y hy r hr
    exact sup_nonneg_of_mem hν

theorem existential_certificate (hbox : lo ≤ hi) (hlo : lo ≤ 0) :
    IsPACBF S integrator (gap δ) (fun _ ↦ id) 2 0 := by
  refine ⟨(data δ gain).α, (data δ gain).β,
    (certificate_iff vp lo hi δ gain hbox hlo gain_classK gain_smooth).mpr ?_⟩
  rw [(gain_deriv 0).deriv]
  norm_num [Examples.PACBFActivation.slope]

end

end Examples.PACBFSACCAlternative
