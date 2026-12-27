module

public import ILeanSafeAutonomyCBF.Dynamics.RelativeDegree
import Mathlib.Analysis.Calculus.Deriv.Comp

set_option linter.style.header false

/-!
# Relative degree for a plant with an unspecified input law

Section 7.1 separates the physical plant from the affine model (7.1). For a
general field we compare rates for all ambient inputs against the value at
zero. This reference need not be admissible. Until the leading order the
rate is independent of this choice. On affine fields the definition reduces
to the certificate of Chapter 3.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.ModelMatching

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Instantaneous rate at state `z` when the current input is `u`. -/
def rate (F : E → U → E) (b : E → ℝ) (z : E) (u : U) : ℝ :=
  fderiv ℝ b z (F z u)

section Plant

variable [Zero U]

/-- Reference derivatives for a plant, without assuming affine input dependence. -/
def chain (F : E → U → E) (b : E → ℝ) : ℕ → E → ℝ
  | 0 => b
  | i + 1 => fun z ↦ rate F (chain F b i) z 0

/-- On a nonempty domain the first input-dependent rate occurs at order `m`.
The input witness may depend on the state. No identifiability is assumed. -/
structure HasInputDegreeOn (F : E → U → E) (b : E → ℝ) (D : Set E) (m : ℕ) : Prop where
  nonempty : D.Nonempty
  pos : 0 < m
  smooth : ∀ i < m, ∀ z ∈ D, DifferentiableAt ℝ (chain F b i) z
  lower : ∀ i, i + 1 < m → ∀ z ∈ D, ∀ u, rate F (chain F b i) z u = rate F (chain F b i) z 0
  leading : ∀ z ∈ D, ∃ u, rate F (chain F b (m - 1)) z u ≠ rate F (chain F b (m - 1)) z 0

variable {F : E → U → E} {D : Set E} {b : E → ℝ} {m n : ℕ}

namespace HasInputDegreeOn

/-- The first input-dependent order is unique. -/
theorem unique (h : HasInputDegreeOn F b D m) (k : HasInputDegreeOn F b D n) : m = n := by
  obtain ⟨z, hz⟩ := h.nonempty
  have hm := h.pos
  have hn := k.pos
  rcases lt_trichotomy m n with hlt | heq | hgt
  · obtain ⟨u, hu⟩ := h.leading z hz
    exact (hu (k.lower (m - 1) (by omega) z hz u)).elim
  · exact heq
  · obtain ⟨u, hu⟩ := k.leading z hz
    exact (hu (h.lower (n - 1) (by omega) z hz u)).elim

variable {u : ℝ → U} {x : ℝ → E} {T : Set ℝ}

/-- Below the input order, the reference chain gives actual time derivatives. -/
theorem iteratedDerivWithin_eq (h : HasInputDegreeOn F b D m)
    (hx : IsSolutionOn (fun p ↦ F p.2 (u p.1)) x T)
    (hD : MapsTo x T D) (hT : UniqueDiffOn ℝ T) {i : ℕ} (hi : i < m) :
    EqOn (iteratedDerivWithin i (b ∘ x) T) (chain F b i ∘ x) T := by
  induction i with
  | zero =>
    rw [iteratedDerivWithin_zero, chain]
    exact fun _ _ ↦ rfl
  | succ i ih =>
    have he := ih (by omega)
    intro t ht
    rw [iteratedDerivWithin_succ, derivWithin_congr he (he ht)]
    have hd := (h.smooth i (by omega) _ (hD ht)).hasFDerivAt.comp_hasDerivWithinAt t (hx t ht)
    exact (hd.derivWithin (hT t ht)).trans (h.lower i hi _ (hD ht) (u t))

/-- At the leading order the derivative uses the actual input, with no
derivative of the input signal required. -/
theorem iteratedDerivWithin_leading (h : HasInputDegreeOn F b D m)
    (hx : IsSolutionOn (fun p ↦ F p.2 (u p.1)) x T)
    (hD : MapsTo x T D) (hT : UniqueDiffOn ℝ T) {t : ℝ} (ht : t ∈ T) :
    iteratedDerivWithin m (b ∘ x) T t = rate F (chain F b (m - 1)) (x t) (u t) := by
  have hm := h.pos
  have he := h.iteratedDerivWithin_eq hx hD hT (show m - 1 < m by omega)
  have hd := (h.smooth (m - 1) (by omega) _ (hD ht)).hasFDerivAt.comp_hasDerivWithinAt t
    (hx t ht)
  have hlast := (hd.congr he (he ht)).derivWithin (hT t ht)
  rwa [← iteratedDerivWithin_succ, Nat.sub_add_cancel hm] at hlast

end HasInputDegreeOn

end Plant

variable [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- The affine field in (7.1), for a fixed choice of the model parameters. -/
def field (S : ControlAffineSystem E U) (z : E) (u : U) : E :=
  S.f z + S.g z u

/-- The reference chain of an affine field is exactly its drift chain. -/
theorem chain_field (S : ControlAffineSystem E U) (b : E → ℝ) (i : ℕ) :
    chain (field S) b i = S.iteratedLieF b i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    funext z
    rw [chain, ih, ControlAffineSystem.iteratedLieF_succ]
    simp only [rate, field, map_zero, add_zero, ControlAffineSystem.lieF]

private theorem rate_constant_iff (S : ControlAffineSystem E U) (b : E → ℝ) (z : E) :
    (∀ u, rate (field S) b z u = rate (field S) b z 0) ↔ S.lieG b z = 0 := by
  simp only [rate, field, map_zero, add_zero, map_add, add_eq_left]
  exact ⟨fun h ↦ ContinuousLinearMap.ext h, fun h u ↦ DFunLike.congr_fun h u⟩

/-- The plant certificate specializes to Definition 3.1 on affine dynamics. -/
theorem hasInputDegreeOn_field_iff {S : ControlAffineSystem E U} {b : E → ℝ}
    {D : Set E} {m : ℕ} :
    HasInputDegreeOn (field S) b D m ↔ S.HasRelativeDegreeOn b D m := by
  constructor
  · intro h
    refine ⟨h.nonempty, h.pos, ?_, ?_, ?_⟩
    · intro i hi
      simpa only [chain_field] using h.smooth i hi
    · intro i hi z hz
      apply (rate_constant_iff _ _ _).mp
      simpa only [chain_field] using h.lower i hi z hz
    · intro z hz hzero
      obtain ⟨u, hu⟩ := h.leading z hz
      rw [chain_field] at hu
      exact hu ((rate_constant_iff _ _ _).mpr hzero u)
  · intro h
    refine ⟨h.nonempty, h.pos, ?_, ?_, ?_⟩
    · intro i hi
      rw [chain_field]
      exact h.smooth i hi
    · intro i hi z hz
      rw [chain_field]
      exact (rate_constant_iff _ _ _).mpr (h.lower i hi z hz)
    · intro z hz
      rw [chain_field, ← not_forall, rate_constant_iff]
      exact h.leading z hz

end SafeAutonomyCBF.ModelMatching
