module

public import ILeanSafeAutonomyCBF.OptimalControl.Hamiltonian
import Mathlib.Analysis.Calculus.FDeriv.Mul

set_option linter.style.header false

/-! # Path multipliers for the Hamiltonian (8.10)

All five families are written with residuals ≤ 0. A pointwise certificate
records feasibility, dual signs and complementary slackness. This is distinct
from strict complementarity, or a junction law for state-constrained arcs.
-/

@[expose] public noncomputable section

namespace SafeAutonomyCBF.FreeOCP

/-- A nonpositive residual, a nonnegative multiplier and zero product. -/
def SlackPair (μ g : ℝ) : Prop := g ≤ 0 ∧ 0 ≤ μ ∧ μ * g = 0

/-- Only an active row can have a positive multiplier. -/
theorem SlackPair.zero_of_strict {μ g : ℝ} (h : SlackPair μ g) (hg : g < 0) : μ = 0 :=
  (mul_eq_zero.mp h.2.2).resolve_right hg.ne

/-- Components in the order of μa through μe in (8.10). -/
structure Multipliers (ι κ σ : Type*) where
  upperU : ι → ℝ
  lowerU : ι → ℝ
  upperX : κ → ℝ
  lowerX : κ → ℝ
  safety : σ → ℝ

variable {E U ι κ σ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] (P : FreeOCP E U ι κ σ)

def Multipliers.zero : Multipliers ι κ σ := ⟨0, 0, 0, 0, 0⟩

/-- All five row tests at a single state and input. -/
structure Complementary (x : E) (u : U) (μ : Multipliers ι κ σ) : Prop where
  upperU : ∀ i, SlackPair (μ.upperU i) (P.box.coord i u - P.box.upper i)
  lowerU : ∀ i, SlackPair (μ.lowerU i) (P.box.lower i - P.box.coord i u)
  upperX : ∀ i, SlackPair (μ.upperX i) (P.states.coord i x - P.states.upper i)
  lowerX : ∀ i, SlackPair (μ.lowerX i) (P.states.lower i - P.states.coord i x)
  safety : ∀ j, SlackPair (μ.safety j) (-P.b j x)

variable {P} {x : E} {u : U} {μ : Multipliers ι κ σ}

/-- Zero multipliers are complementary at every point meeting the three
families of path constraints, including on their boundary. -/
theorem zero_complementary_iff :
    P.Complementary x u Multipliers.zero ↔
      u ∈ P.sys.inputs ∧ x ∈ P.states.inputs ∧ ∀ j, 0 ≤ P.b j x := by
  rw [P.inputs_eq]
  constructor
  · intro h
    exact ⟨fun i ↦ ⟨sub_nonpos.mp (h.lowerU i).1, sub_nonpos.mp (h.upperU i).1⟩,
      fun i ↦ ⟨sub_nonpos.mp (h.lowerX i).1, sub_nonpos.mp (h.upperX i).1⟩,
      fun j ↦ neg_nonpos.mp (h.safety j).1⟩
  rintro ⟨hu, hx, hb⟩
  exact ⟨fun i ↦ ⟨sub_nonpos.mpr (hu i).2, le_rfl, zero_mul _⟩,
    fun i ↦ ⟨sub_nonpos.mpr (hu i).1, le_rfl, zero_mul _⟩,
    fun i ↦ ⟨sub_nonpos.mpr (hx i).2, le_rfl, zero_mul _⟩,
    fun i ↦ ⟨sub_nonpos.mpr (hx i).1, le_rfl, zero_mul _⟩,
    fun j ↦ ⟨neg_nonpos.mpr (hb j), le_rfl, zero_mul _⟩⟩

/-- Strict inequalities force all five families to vanish. -/
theorem Complementary.zero_of_inactive (h : P.Complementary x u μ) (hi : P.Inactive x u) :
    μ = Multipliers.zero := by
  have a : μ.upperU = 0 := funext fun i ↦
    (h.upperU i).zero_of_strict (sub_neg.mpr (hi.1 i).2)
  have b : μ.lowerU = 0 := funext fun i ↦
    (h.lowerU i).zero_of_strict (sub_neg.mpr (hi.1 i).1)
  have c : μ.upperX = 0 := funext fun i ↦
    (h.upperX i).zero_of_strict (sub_neg.mpr (hi.2.1 i).2)
  have d : μ.lowerX = 0 := funext fun i ↦
    (h.lowerX i).zero_of_strict (sub_neg.mpr (hi.2.1 i).1)
  have e : μ.safety = 0 := funext fun j ↦
    (h.safety j).zero_of_strict (neg_neg_of_pos (hi.2.2 j))
  change Multipliers.mk μ.upperU μ.lowerU μ.upperX μ.lowerX μ.safety = _
  rw [a, b, c, d, e]
  rfl

variable [Fintype ι] [Fintype κ] [Fintype σ]
  (A : E →L[ℝ] E) (B : U →L[ℝ] E) (β t : ℝ) (v : E →L[ℝ] ℝ)

/-- Pointwise augmented Hamiltonian (8.10), with the safety residual −b. -/
def augmented (P : FreeOCP E U ι κ σ) (A : E →L[ℝ] E) (B : U →L[ℝ] E) (β t : ℝ)
    (x : E) (u : U) (v : E →L[ℝ] ℝ) (μ : Multipliers ι κ σ) : ℝ :=
  P.hamiltonian A B β t x u v +
    (∑ i, (μ.upperU i * (P.box.coord i u - P.box.upper i) +
      μ.lowerU i * (P.box.lower i - P.box.coord i u))) +
    (∑ i, (μ.upperX i * (P.states.coord i x - P.states.upper i) +
      μ.lowerX i * (P.states.lower i - P.states.coord i x))) +
    ∑ j, μ.safety j * (-P.b j x)

/-- At a complementary point the values coincide even on active rows. -/
theorem Complementary.value (h : P.Complementary x u μ) :
    P.augmented A B β t x u v μ = P.hamiltonian A B β t x u v := by
  simp only [augmented, fun i ↦ (h.upperU i).2.2, fun i ↦ (h.lowerU i).2.2,
    fun i ↦ (h.upperX i).2.2, fun i ↦ (h.lowerX i).2.2, fun j ↦ (h.safety j).2.2,
    add_zero, Finset.sum_const_zero]

/-- With inactive rows, freeze the multipliers at that point. The two
functions then agree for every state and input, so they can be differentiated. -/
theorem Complementary.reduction (h : P.Complementary x u μ) (hi : P.Inactive x u)
    (y : E) (w : U) :
    P.augmented A B β t y w v μ = P.hamiltonian A B β t y w v := by
  simp [augmented, h.zero_of_inactive hi, Multipliers.zero]

/-- Input derivative, including both box contributions with their signs. -/
theorem augmented_input {r : U →L[ℝ] ℝ}
    (hu : HasFDerivAt (fun w ↦ P.C x w t) r u) (μ : Multipliers ι κ σ) :
    HasFDerivAt (fun w ↦ P.augmented A B β t x w v μ)
      (r + v.comp B + ∑ i, (μ.upperU i • P.box.coord i + μ.lowerU i • (-P.box.coord i))) u := by
  have hi := HasFDerivAt.fun_sum (u := Finset.univ) fun (i : ι) _ ↦
    (((P.box.coord i).hasFDerivAt (x := u)).sub_const (P.box.upper i) |>.const_mul
      (μ.upperU i)).fun_add (((P.box.coord i).hasFDerivAt (x := u)).const_sub
      (P.box.lower i) |>.const_mul (μ.lowerU i))
  exact (((hamiltonian_input A B β v hu).fun_add hi).add_const _).add_const _

/-- State derivative at fixed multipliers, including the negative safety gradients. -/
theorem augmented_state {q : E →L[ℝ] ℝ} (hx : HasFDerivAt (fun y ↦ P.C y u t) q x)
    (μ : Multipliers ι κ σ) :
    HasFDerivAt (fun y ↦ P.augmented A B β t y u v μ)
      (q + v.comp A + (∑ i, (μ.upperX i • P.states.coord i + μ.lowerX i • (-P.states.coord i))) +
        ∑ j, μ.safety j • (-fderiv ℝ (P.b j) x)) x := by
  have hi := HasFDerivAt.fun_sum (u := Finset.univ) fun (i : κ) _ ↦
    (((P.states.coord i).hasFDerivAt (x := x)).sub_const (P.states.upper i) |>.const_mul
      (μ.upperX i)).fun_add (((P.states.coord i).hasFDerivAt (x := x)).const_sub
      (P.states.lower i) |>.const_mul (μ.lowerX i))
  have hs := HasFDerivAt.fun_sum (u := Finset.univ) fun (j : σ) _ ↦
    (((P.smooth j).differentiable one_ne_zero x).hasFDerivAt.neg.const_mul (μ.safety j))
  exact (((hamiltonian_state A B β v hx).add_const _).fun_add hi).fun_add hs

end SafeAutonomyCBF.FreeOCP
