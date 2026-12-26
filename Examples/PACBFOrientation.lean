module

public import Examples.PACBFActivationGain
public import Examples.DoubleIntegrator
public import ILeanSafeAutonomyCBF.Synthesis.AdaptiveQP
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Orientation of a scalar PACBF channel in (6.18)–(6.22)

Physical inputs are bounded. At any nonzero orientation g the auxiliary
rate gν can still range over the whole real line. Keep ν, in its original
coordinates, in the objective.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.PACBF
open Examples.PACBFActivation (gain slope gain_classK gain_deriv gain_smooth gain_nonpos gain_pos)

namespace Examples.PACBFOrientation

@[expose] public noncomputable section

abbrev State := (ℝ × ℝ) × ℝ
abbrev Aux := Fin 1 → ℝ
abbrev Cmd := Choice (ℝ × Aux) 1

def S : ControlAffineSystem (ℝ × ℝ) ℝ :=
  { DoubleIntegrator.integrator with inputs := Icc (-1) 1, closed_inputs := isClosed_Icc }

def A (g : ℝ) : ControlAffineSystem ℝ Aux where
  f _ := 0
  g _ := g • ContinuousLinearMap.proj (0 : Fin 1)
  inputs := univ
  closed_inputs := isClosed_univ
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def D : Data (ℝ × ℝ) ℝ where
  m := 2
  b := Prod.fst
  p _ := id
  α j := if j = 0 then gain else id
  β _ _ := id

theorem dynamics (g : ℝ) (y : State) (w : ℝ × Aux) :
    (joint S (A g)).f y + (joint S (A g)).g y w = ((y.1.2, w.1), g * w.2 0) := by
  rcases w with ⟨u, ν⟩
  simp [joint, augment, S, DoubleIntegrator.integrator, A]

theorem degree : S.HasRelativeDegreeOn Prod.fst univ 2 := by
  have h := DoubleIntegrator.position_degree
  refine ⟨h.nonempty, h.pos, ?_, ?_, h.leading⟩
  · intro i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact h.smooth 0 hi
    · exact h.smooth 1 hi
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact h.lower 0 hi

theorem aux_row (g t p : ℝ) (ν : Aux) :
    (A g).hocbfValue (id ∘ Prod.snd) (fun _ ↦ id) 1 (t, p) ν = p + g * ν 0 := by
  rw [hocbfValue, hocbfPsi_autonomous]
  change (A g).lieF id p + p + (A g).lieG id p ν = _
  simp [lieF, lieG, A, fderiv_id]

theorem aux_iff (g t p : ℝ) (ν : Aux) :
    ν ∈ (A g).hocbfInputs (id ∘ Prod.snd) (fun _ ↦ id) 1 (t, p) ↔ 0 ≤ p + g * ν 0 := by
  rw [mem_hocbfInputs_iff, aux_row]
  exact and_iff_right (mem_univ _)

theorem decisions_iff (g t p : ℝ) (w : ℝ × Aux) :
    w ∈ decisions S (A g) D t p ↔ w.1 ∈ Icc (-1) 1 ∧ 0 ≤ p + g * w.2 0 := by
  constructor
  · intro h
    exact ⟨h.1, (aux_iff g t p w.2).mp (h.2.2 0 (by decide))⟩
  · rintro ⟨hu, hν⟩
    refine ⟨hu, mem_univ _, ?_⟩
    intro j hj
    change j + 1 < 2 at hj
    obtain rfl : j = 0 := by omega
    exact (aux_iff g t p w.2).mpr hν

theorem aux_degree {g : ℝ} (hg : g ≠ 0) : (A g).HasRelativeDegreeOn id univ 1 := by
  apply hasRelativeDegreeOn_one_iff.mpr
  refine ⟨univ_nonempty, fun _ _ ↦ differentiableAt_id, ?_⟩
  intro z _ h
  have hz := DFunLike.congr_fun h (fun _ ↦ 1)
  exact hg (by simpa [lieG, A, fderiv_id] using hz)

theorem aux_certificate {g : ℝ} (hg : g ≠ 0) :
    (A g).IsHOCBFWith (id ∘ Prod.snd) (fun _ ↦ id) 1 0 := by
  apply isHOCBFWith_of_inputs _ (fun t _ z _ ↦
    ⟨fun _ ↦ -z / g, (aux_iff g t z _).mpr (by rw [mul_div_cancel₀ _ hg, add_neg_cancel])⟩)
  refine ⟨?_, fun _ _ _ ↦ contDiff_snd.contDiffAt, ?_, ?_, ?_, fun _ _ _ ↦ rfl⟩
  · apply hasTimeRelativeDegreeOn_autonomous_iff.mpr
    exact (aux_degree hg).mono (subset_univ _) ((nonempty_Ici.prod univ_nonempty).image _)
  · intro j _
    exact Or.inr ⟨⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩, strictMono_id.strictMonoOn _, rfl⟩,
      differentiable_id.differentiableOn⟩
  · intro j hj _ _ _
    obtain rfl : j = 0 := by omega
    exact differentiableAt_snd
  · intro j hj
    omega

theorem first (g : ℝ) : psi S (A g) D 1 = fun y ↦ y.1.2 + y.2 * gain y.1.1 := by
  funext y
  change (joint S (A g)).lieF (fun a ↦ a.1.1) y + y.2 * gain y.1.1 = _
  rw [lieF]
  erw [(hasFDerivAt_fst (𝕜 := ℝ) (p := y)).fst.fderiv]
  simp [joint, augment, S, DoubleIntegrator.integrator]

theorem regular (g : ℝ) : Regular S (A g) D := by
  constructor
  · intro j hj
    change j < 2 at hj
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact differentiable_fst.fst
    · rw [first]
      have hg := gain_smooth.differentiable one_ne_zero
      exact differentiable_fst.snd.add (differentiable_snd.mul (hg.comp differentiable_fst.fst))
  · intro j hj y
    change j + 1 < 2 at hj
    obtain rfl : j = 0 := by omega
    change (joint S (A g)).lieG (fun a ↦ a.1.1) y = 0
    rw [lieG]
    erw [(hasFDerivAt_fst (𝕜 := ℝ) (p := y)).fst.fderiv]
    apply ContinuousLinearMap.ext
    intro w
    simp [joint, augment, S, DoubleIntegrator.integrator]

theorem signs : Signs D := by
  constructor
  · intro j _ x hx
    by_cases h : j = 0
    · simpa [D, h] using gain_nonpos hx
    · simpa [D, h] using hx.le
  · exact fun _ _ _ _ _ hx ↦ hx.le

/-- The actual drift of the first weighted level. -/
def O (y : State) := y.2 * slope y.1.1 * y.1.2

theorem drift (g : ℝ) (y : State) :
    (joint S (A g)).lieF (psi S (A g) D 1) y = O y := by
  have h := hasFDerivAt_fst (𝕜 := ℝ) (p := y)
  have hg := (gain_deriv y.1.1).comp_hasFDerivAt y h.fst
  rw [first, lieF]
  erw [(h.snd.add (hasFDerivAt_snd.mul hg)).fderiv]
  simp [joint, augment, S, DoubleIntegrator.integrator, A, O]
  ring

theorem row (g : ℝ) (y : State) (w : ℝ × Aux) :
    (joint S (A g)).lieG (psi S (A g) D 1) y w = w.1 + g * w.2 0 * gain y.1.1 := by
  have h := hasFDerivAt_fst (𝕜 := ℝ) (p := y)
  have hg := (gain_deriv y.1.1).comp_hasFDerivAt y h.fst
  rw [first, lieG]
  erw [(h.snd.add (hasFDerivAt_snd.mul hg)).fderiv]
  simp [joint, augment, S, DoubleIntegrator.integrator, A, mul_comm]

theorem exact_value (g : ℝ) (y : State) (r : ℝ) (w : ℝ × Aux) :
    value S (A g) D y r w = O y + (w.1 + g * w.2 0 * gain y.1.1) +
      r * (y.1.2 + y.2 * gain y.1.1) := by
  change (joint S (A g)).lieF (psi S (A g) D 1) y +
    (joint S (A g)).lieG (psi S (A g) D 1) y w + r * psi S (A g) D 1 y = _
  rw [drift, row, first]

theorem expansion (g : ℝ) : printed S (A g) D O = value S (A g) D := by
  funext y r w
  have hd : leadingDrift S (A g) D y = 0 := by
    simp only [leadingDrift, D, Nat.reduceSub, Finset.sum_range_one, Nat.reduceAdd]
    change DoubleIntegrator.integrator.lieF (DoubleIntegrator.integrator.lieF Prod.fst) y.1 +
      (A g).lieF id y.2 * _ = _
    rw [DoubleIntegrator.lieF_position, DoubleIntegrator.lieF_velocity]
    simp [lieF, A]
  apply (printed_eq_value_iff O y r).mpr
  constructor
  · change O y = (joint S (A g)).lieF (psi S (A g) D 1) y - leadingDrift S (A g) D y
    rw [drift, hd, sub_zero]
  · intro v
    change leadingInput S (A g) D y v = (joint S (A g)).lieG (psi S (A g) D 1) y v
    rw [row]
    simp only [leadingInput, D, Nat.reduceSub, Finset.sum_range_one, Nat.reduceAdd]
    change DoubleIntegrator.integrator.lieG (DoubleIntegrator.integrator.lieF Prod.fst) y.1 v.1 +
      (A g).lieG id y.2 v.2 * gain y.1.1 = _
    rw [DoubleIntegrator.lieF_position, DoubleIntegrator.lieG_velocity]
    simp [lieG, A, fderiv_id]

theorem safe_iff (g : ℝ) (y : State) (t : ℝ) :
    y ∈ safe S (A g) D t ↔ 0 ≤ y.1.1 ∧ 0 ≤ y.1.2 + y.2 * gain y.1.1 ∧ 0 ≤ y.2 := by
  constructor
  · intro h
    have hp := h.1 1 (by decide)
    rw [first] at hp
    exact ⟨h.1 0 (by decide), hp, h.2 0 (by decide) 0 (by decide)⟩
  · rintro ⟨hx, hp, hz⟩
    constructor
    · intro j hj
      change j < 2 at hj
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · exact hx
      · rw [first]
        exact hp
    · intro j hj i hi
      change j + 1 < 2 at hj
      change i < 2 - (j + 1) at hi
      obtain rfl : i = 0 := by omega
      exact hz

/-- Work on the full main intersection, including negative p. At x = 0
both α and α′ vanish. For x > 0 choose a rate before dividing by g. -/
theorem witness {g : ℝ} (hg : g ≠ 0) (t : ℝ) (y : State) (hy : y ∈ region S (A g) D)
    (r : ℝ) (hr : 0 ≤ r) :
    ∃ ν, (0, ν) ∈ PACBF.inputs S (A g) D (value S (A g) D) t y r := by
  have hx : 0 ≤ y.1.1 := hy 0 (by decide)
  have hv := hy 1 (by decide)
  rw [first] at hv
  suffices h : ∃ q, 0 ≤ y.2 + q ∧ 0 ≤ O y + q * gain y.1.1 by
    obtain ⟨q, hq, hrow⟩ := h
    refine ⟨fun _ ↦ q / g, (decisions_iff _ _ _ _).mpr ⟨by norm_num, ?_⟩, ?_⟩
    · change 0 ≤ y.2 + g * (q / g)
      rwa [mul_div_cancel₀ _ hg]
    · rw [exact_value]
      dsimp only
      rw [mul_div_cancel₀ _ hg, zero_add]
      exact add_nonneg hrow (mul_nonneg hr hv)
  rcases hx.eq_or_lt with h | h
  · exact ⟨-y.2, by simp, by simp [O, ← h, gain, slope]⟩
  · let q := max (-y.2) (-O y / gain y.1.1)
    have hl : -y.2 ≤ q := le_max_left _ _
    have hu : -O y / gain y.1.1 ≤ q := le_max_right _ _
    exact ⟨q, by linarith, by linarith [(div_le_iff₀ (gain_pos h)).mp hu]⟩

theorem certificate {g : ℝ} (hg : g ≠ 0) : IsPACBFWith S (A g) D (value S (A g) D) 0 := by
  refine ⟨degree, ?_, ?_, ?_, ?_⟩
  · intro j hj
    change j + 1 < 2 at hj
    obtain rfl : j = 0 := by omega
    exact aux_certificate hg
  · intro j hj
    change j < 2 at hj
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact gain_classK
    · exact ⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩, strictMono_id.strictMonoOn _, rfl⟩
  · intro j hj
    change j + 1 < 2 at hj
    obtain rfl : j = 0 := by omega
    exact gain_smooth.contDiffOn
  · intro t _ y hy r hr
    obtain ⟨ν, hν⟩ := witness hg t y hy r hr
    exact sup_nonneg_of_mem hν

theorem printed_certificate {g : ℝ} (hg : g ≠ 0) : IsBookPACBFWith S (A g) D O 0 := by
  rw [IsBookPACBFWith, expansion]
  exact certificate hg

def bounds : TimedBox ℝ Unit where
  coord _ := ContinuousLinearMap.id ℝ ℝ
  lower _ _ := -1
  upper _ _ := 1
  lower_lip _ := ⟨_, LipschitzWith.const _⟩
  upper_lip _ := ⟨_, LipschitzWith.const _⟩

def obj : Objective 1 :=
  ⟨fun s ↦ s ^ 2, 1, 1 / 4, fun _ ↦ 1 / 4, fun _ ↦ 1 / 4, 1 / 4, 1, 1, 1, 1⟩

theorem valid : obj.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y _ h
    exact pow_lt_pow_left₀ h hx (by decide : 2 ≠ 0)
  all_goals norm_num [obj, Fin.sum_univ_one]

theorem scale : obj.CorrectScale (Icc (-1 : ℝ) 1) := by
  apply IsGreatest.isLUB
  refine ⟨⟨1, by norm_num, by norm_num [obj]⟩, ?_⟩
  rintro _ ⟨u, ⟨hl, hu⟩, rfl⟩
  simp only [obj, Real.norm_eq_abs, sq_abs]
  nlinarith

/-- The last block has order 1, so the moving target is the constant 1. -/
def error := trackingError (n := 0) (fun _ ↦ id) (fun _ ↦ 0) 1 (Z := ℝ)

def design (g : ℝ) : Design (ℝ × ℝ) ℝ ℝ Unit D where
  order := by decide
  plant := S
  aux := A g
  bounds := bounds
  error _ := error
  rate _ := 1
  rate_pos _ := zero_lt_one
  objective := obj

def start : State := ((1, 0), 1)

theorem initial (g : ℝ) : start ∈ safe S (A g) D 0 := by
  rw [safe_iff]
  norm_num [start, gain]

abbrev point (g : ℝ) : Program (ℝ × Aux) 1 := (design g).point 0 start

def cmd (ν : ℝ) : Cmd := ((0, fun _ ↦ ν), 1, 0)

theorem soft (g : ℝ) (w : ℝ × Aux) (i : Fin 1) : (point g).soft w i = 0 := by
  change (A g).clfValue (trackingCLF error) 1 1 w.2 = _
  have hd : DifferentiableAt ℝ error 1 := differentiableAt_id.sub_const 1
  rw [trackingCLF_value _ hd, show error 1 = 0 from sub_self 1]
  ring

theorem main (g : ℝ) (w : Cmd) :
    (point g).offset w.1 + w.2.1 * (point g).slope = w.1.1 + g * w.1.2 0 + w.2.1 := by
  change value S (A g) D start 0 w.1 + w.2.1 * psi S (A g) D 1 start = _
  rw [exact_value, first]
  norm_num [start, gain, O]

theorem domain (g : ℝ) (w : ℝ × Aux) :
    w ∈ (point g).domain ↔ w.1 ∈ Icc (-1) 1 ∧ 0 ≤ 1 + g * w.2 0 := by
  change w ∈ decisions S (A g) D 0 1 ∧ w.1 ∈ (bounds.atTime 0).inputs ↔ _
  rw [decisions_iff]
  exact ⟨And.left, fun h ↦ ⟨h, fun _ ↦ h.1⟩⟩

theorem feasible (g : ℝ) (w : Cmd) :
    (point g).Feasible w ↔ w.1.1 ∈ Icc (-1) 1 ∧ 0 ≤ 1 + g * w.1.2 0 ∧
      0 ≤ w.2.1 ∧ 0 ≤ w.1.1 + g * w.1.2 0 + w.2.1 ∧ 0 ≤ w.2.2 0 := by
  unfold Program.Feasible
  erw [domain g w.1, main g w]
  constructor
  · rintro ⟨⟨hu, hv⟩, hr, hm, hs⟩
    exact ⟨hu, hv, hr, hm, (soft g w.1 0).symm.le.trans (hs 0)⟩
  · rintro ⟨hu, hv, hr, hm, hs⟩
    refine ⟨⟨hu, hv⟩, hr, hm, fun i ↦ ?_⟩
    rw [Subsingleton.elim i 0]
    exact (soft g w.1 0).le.trans hs

theorem cost (g : ℝ) (w : Cmd) :
    (point g).cost w = (w.1.1 ^ 2 + w.1.2 0 + w.2.2 0 ^ 2 + (w.2.1 - 1) ^ 2) / 4 := by
  change obj.normalized w.1.1 w.1.2 w.2.2 w.2.1 = _
  simp [obj, Objective.normalized, Real.norm_eq_abs]
  ring

/-- The raw integrand on the same frozen feasible set. -/
def raw (g : ℝ) : Program (ℝ × Aux) 1 :=
  { point g with cost := fun w ↦ obj.raw w.1.1 w.1.2 w.2.2 w.2.1 }

theorem raw_cost (g : ℝ) (w : Cmd) :
    (raw g).cost w = w.1.1 ^ 2 + (w.1.2 0 + w.2.2 0 ^ 2 + (w.2.1 - 1) ^ 2) / 4 := by
  simp [raw, obj, Objective.raw, Real.norm_eq_abs]
  ring

theorem quadratic (g : ℝ) :
    IsQuadraticObjective (point g).cost ∧ IsQuadraticObjective (raw g).cost :=
  ⟨obj.quadratic_normalized isQuadraticObjective_norm_sq,
    obj.quadratic_raw isQuadraticObjective_norm_sq⟩

end

end Examples.PACBFOrientation
