module

public import ILeanSafeAutonomyCBF.HOCBF.DirectChannels
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Second-order direct coefficients in (3.16) and (3.19)

A scalar auxiliary state contributes J s to the original input. Its
state-dependent input gain must also be differentiated. Compare the actual
row with the original-drift coefficient while keeping the value at n = 0.
This tests precisely a remainder independent of the direct command.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.IntegralExtension

open ControlAffineSystem

variable {E U N V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup N] [NormedSpace ℝ N]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {S : ControlAffineSystem E U}
  (W : IntegralExtension S ℝ N V ι)

/-- The short channel's contribution per unit auxiliary state. -/
def shortGain (b : E → ℝ) (x : E) : ℝ := S.lieG b x (W.J 1)

/-- The direct row computed using the original drift. -/
def originalDirect (b : E → ℝ) (x : E) (n : N) : ℝ := S.lieG (S.lieF b) x (W.R n)

/-- The mixed derivative of the short gain in the physical direct direction. -/
def mixedDirect (b : E → ℝ) (x : E) (n : N) : ℝ := S.lieG (W.shortGain b) x (W.R n)

/-- The direct row computed using the full augmented drift. -/
def augmentedDirect (b : E → ℝ) (x : E) (s : ℝ) (n : N) : ℝ :=
  W.system.lieG (W.system.lieF (b ∘ Prod.fst)) (x, s) (n, 0)

/-- Replace only the direct coefficient in the actual second-order value.
No assumption about the other printed terms is made. -/
def originalDirectValue (b : E → ℝ) (α : ℕ → ℝ → ℝ) (p : ℝ × E × ℝ) (n : N) (v : V) : ℝ :=
  W.system.hocbfValue (integralOutput b) α 2 p (0, v) + W.originalDirect b p.2.1 n

variable {b : E → ℝ} {x : E} {α : ℕ → ℝ → ℝ} {a t : ℝ}

/-- The projected drift contains the short gain multiplied by the auxiliary state. -/
theorem lieF_integralOutput (hb : Differentiable ℝ b) :
    W.system.lieF (b ∘ Prod.fst) = fun y ↦ S.lieF b y.1 + y.2 * W.shortGain b y.1 := by
  funext ⟨x, s⟩
  rw [lieF, fderiv_comp (x, s) (hb x) differentiableAt_fst, fderiv_fst]
  change fderiv ℝ b x (S.f x + S.g x (W.J s)) =
    fderiv ℝ b x (S.f x) + s * fderiv ℝ b x (S.g x (W.J 1))
  have hs : W.J s = s • W.J 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  rw [map_add, hs, map_smul, map_smul, smul_eq_mul]

/-- Product rule along (g R n, 0). The second component of this
direction vanishes, but the derivative of the short gain need not. -/
theorem augmentedDirect_eq (hb : Differentiable ℝ b) (hf : DifferentiableAt ℝ (S.lieF b) x)
    (hs : DifferentiableAt ℝ (W.shortGain b) x) (s : ℝ) (n : N) :
    W.augmentedDirect b x s n = W.originalDirect b x n + s * W.mixedDirect b x n := by
  have hfst := hasFDerivAt_fst (𝕜 := ℝ) (p := (x, s))
  have hd := (hf.hasFDerivAt.comp (x, s) hfst).add
    (hasFDerivAt_snd.mul (hs.hasFDerivAt.comp (x, s) hfst))
  rw [augmentedDirect, W.lieF_integralOutput hb, lieG, ContinuousLinearMap.comp_apply]
  change fderiv ℝ ((S.lieF b ∘ Prod.fst) + Prod.snd * (W.shortGain b ∘ Prod.fst))
    (x, s) (W.system.g (x, s) (n, 0)) = _
  rw [hd.fderiv]
  change fderiv ℝ (S.lieF b) x (S.g x (W.R n)) +
    (s * fderiv ℝ (W.shortGain b) x (S.g x (W.R n)) + W.shortGain b x * (W.aux.g s 0)) = _
  rw [map_zero, mul_zero, add_zero]
  rfl

/-- Pointwise equality includes the exceptional auxiliary state zero. -/
theorem augmentedDirect_eq_original_iff (hb : Differentiable ℝ b)
    (hf : DifferentiableAt ℝ (S.lieF b) x) (hs : DifferentiableAt ℝ (W.shortGain b) x)
    (s : ℝ) (n : N) :
    W.augmentedDirect b x s n = W.originalDirect b x n ↔ s = 0 ∨ W.mixedDirect b x n = 0 := by
  rw [W.augmentedDirect_eq hb hf hs, add_eq_left, mul_eq_zero]

/-- On any auxiliary set containing a nonzero state, equality throughout
is equivalent to vanishing of the mixed term in this direction. -/
theorem augmentedDirect_eq_original_on_iff (hb : Differentiable ℝ b)
    (hf : DifferentiableAt ℝ (S.lieF b) x) (hs : DifferentiableAt ℝ (W.shortGain b) x)
    {D : Set ℝ} (hD : ∃ s ∈ D, s ≠ 0) (n : N) :
    (∀ s ∈ D, W.augmentedDirect b x s n = W.originalDirect b x n) ↔
      W.mixedDirect b x n = 0 := by
  obtain ⟨s, hmem, hne⟩ := hD
  exact ⟨fun h ↦ ((W.augmentedDirect_eq_original_iff hb hf hs s n).mp
    (h s hmem)).resolve_left hne,
    fun h r _ ↦ (W.augmentedDirect_eq_original_iff hb hf hs r n).mpr (.inr h)⟩

/-- Transfer the spatial calculation to the actual recursive input row. -/
theorem recursiveDirect_eq (hc : W.system.HasHOCBFChain (integralOutput b) α 2 a)
    (ht : a ≤ t) (x : E) (s : ℝ) (n : N) :
    W.system.timeLieG (W.system.hocbfPsi (integralOutput b) α 1) (t, x, s) (n, 0) =
      W.augmentedDirect b x s n := by
  rw [hc.last t ht (x, s), ← W.directRow_eq]
  rfl

/-- The same decision sees precisely the mixed correction in the last inequality. -/
theorem value_sub_originalDirectValue (hb : Differentiable ℝ b)
    (hf : DifferentiableAt ℝ (S.lieF b) x) (hs : DifferentiableAt ℝ (W.shortGain b) x)
    (hc : W.system.HasHOCBFChain (integralOutput b) α 2 a) (ht : a ≤ t)
    (s : ℝ) (n : N) (v : V) :
    W.system.hocbfValue (integralOutput b) α 2 (t, x, s) (n, v) -
      W.originalDirectValue b α (t, x, s) n v = s * W.mixedDirect b x n := by
  rw [W.value_split, originalDirectValue, hocbfValue]
  simp only [show 2 - 1 = (1 : ℕ) from rfl, W.recursiveDirect_eq hc ht,
    W.augmentedDirect_eq hb hf hs]
  ring

/-- On a restricted, nonempty decision set the correction only needs
to be constant there. The reference command need not be zero. -/
theorem exists_directIndependentOn_iff (hb : Differentiable ℝ b)
    (hf : DifferentiableAt ℝ (S.lieF b) x) (hs : DifferentiableAt ℝ (W.shortGain b) x)
    (hc : W.system.HasHOCBFChain (integralOutput b) α 2 a) (ht : a ≤ t) (s : ℝ) (v : V)
    {D : Set N} {n₀ : N} (h₀ : n₀ ∈ D) :
    (∃ r : ℝ, ∀ n ∈ D, W.system.hocbfValue (integralOutput b) α 2 (t, x, s) (n, v) =
      r + W.originalDirect b x n) ↔
      ∀ n ∈ D, s * W.mixedDirect b x n = s * W.mixedDirect b x n₀ := by
  have hv := fun n ↦ W.value_sub_originalDirectValue hb hf hs hc ht s n v
  constructor
  · rintro ⟨r, hr⟩ n hn
    rw [← hv n, ← hv n₀, hr n hn, hr n₀ h₀, originalDirectValue, originalDirectValue]
    ring
  · intro h
    refine ⟨W.system.hocbfValue (integralOutput b) α 2 (t, x, s) (0, v) +
      s * W.mixedDirect b x n₀, fun n hn ↦ ?_⟩
    rw [← h n hn, ← hv n, originalDirectValue]
    ring

/-- A single remainder independent of n exists on the entire ambient
decision space iff the correction vanishes on every direct direction. -/
theorem exists_directIndependent_iff (hb : Differentiable ℝ b)
    (hf : DifferentiableAt ℝ (S.lieF b) x) (hs : DifferentiableAt ℝ (W.shortGain b) x)
    (hc : W.system.HasHOCBFChain (integralOutput b) α 2 a) (ht : a ≤ t) (s : ℝ) (v : V) :
    (∃ r : ℝ, ∀ n : N, W.system.hocbfValue (integralOutput b) α 2 (t, x, s) (n, v) =
      r + W.originalDirect b x n) ↔ ∀ n : N, s * W.mixedDirect b x n = 0 := by
  have hv := fun n ↦ W.value_sub_originalDirectValue hb hf hs hc ht s n v
  constructor
  · rintro ⟨r, hr⟩ n
    have hz := hr 0
    simp only [originalDirect, map_zero, add_zero] at hz
    rw [← hv, originalDirectValue, hr n, hz, sub_self]
  · intro h
    exact ⟨_, fun n ↦ sub_eq_zero.mp ((hv n).trans (h n))⟩

/-- In the constant-gain case the original direct coefficient is exact. -/
theorem value_eq_of_shortGain_const (hb : Differentiable ℝ b)
    (hf : DifferentiableAt ℝ (S.lieF b) x)
    (hc : W.system.HasHOCBFChain (integralOutput b) α 2 a) (ht : a ≤ t)
    {k : ℝ} (hk : ∀ y, W.shortGain b y = k) (s : ℝ) (n : N) (v : V) :
    W.system.hocbfValue (integralOutput b) α 2 (t, x, s) (n, v) =
      W.originalDirectValue b α (t, x, s) n v := by
  have he : W.shortGain b = fun _ ↦ k := funext hk
  have hs : DifferentiableAt ℝ (W.shortGain b) x := he.symm ▸ differentiableAt_const _
  apply sub_eq_zero.mp
  rw [W.value_sub_originalDirectValue hb hf hs hc ht, mixedDirect, he, lieG,
    fderiv_const_apply, ContinuousLinearMap.comp_apply, zero_apply, mul_zero]

end SafeAutonomyCBF.IntegralExtension
