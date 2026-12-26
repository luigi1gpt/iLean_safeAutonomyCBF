module

public import ILeanSafeAutonomyCBF.Adaptive.PACBF
public import ILeanSafeAutonomyCBF.Adaptive.Relaxation
public import ILeanSafeAutonomyCBF.Dynamics.GlobalExistence
public import ILeanSafeAutonomyCBF.Invariance.SafeExistence

set_option linter.style.header false

/-! # Existence and safety for adaptive barrier feedbacks

Theorems 6.1 and 6.4 control the given solutions. Supply existence at the
specified state or obtain it from the whole joint closed-loop field.
-/

public section

open Set
open scoped NNReal

namespace SafeAutonomyCBF

variable {E U Z V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {S : ControlAffineSystem E U} {A : ControlAffineSystem Z V}
  {a : ℝ} {z : E × Z} {k : ℝ × (E × Z) → U × V} {K : ℝ≥0}

namespace PACBF

variable {D : Data E Z} {r : ℝ → ℝ}

/-- Project an existence witness at this joint start using Theorem 6.1.
The execution premise concerns actual solutions from safe initial states. -/
theorem IsPACBFOnSafeWith.exists_safe (h : IsPACBFOnSafeWith S A D (value S A D) a)
    (hreg : Regular S A D) (hs : Signs D) (hr : ∀ t ≥ a, 0 ≤ r t)
    (hu : ∀ y, IsSolutionFrom ((joint S A).closedLoop k) y a → y a ∈ safe S A D a →
      ∀ t ≥ a, k (t, y t) ∈ inputs S A D (value S A D) t (y t) (r t))
    (hex : HasSolutionFrom ((joint S A).closedLoop k) a z) (hz : z ∈ safe S A D a) :
    ∃ y, IsSolutionFrom ((joint S A).closedLoop k) y a ∧ y a = z ∧
      ∀ t ≥ a, y t ∈ safe S A D t ∧ 0 ≤ D.b (y t).1 := by
  obtain ⟨y, hy, he, hm⟩ :=
    (h.forwardInvariant hreg hs hr hu).exists_safe_solution hex hz
  exact ⟨y, hy, he, fun t ht ↦ ⟨hm t ht, (safe_outputs h.degree.pos (hm t ht)).1⟩⟩

/-- A uniform state Lipschitz bound on the joint field and time continuity
supply the PACBF solution independently of the safety proof. -/
theorem IsPACBFOnSafeWith.exists_safe_of_lipschitz [CompleteSpace E] [CompleteSpace Z]
    (h : IsPACBFOnSafeWith S A D (value S A D) a)
    (hreg : Regular S A D) (hs : Signs D) (hr : ∀ t ≥ a, 0 ≤ r t)
    (hu : ∀ t ≥ a, ∀ y, k (t, y) ∈ inputs S A D (value S A D) t y (r t))
    (hL : ∀ t ≥ a, LipschitzWith K (fun x ↦ (joint S A).closedLoop k (t, x)))
    (hc : ∀ x, ContinuousOn (fun t ↦ (joint S A).closedLoop k (t, x)) (Ici a))
    (hz : z ∈ safe S A D a) :
    ∃ y, IsSolutionFrom ((joint S A).closedLoop k) y a ∧ y a = z ∧
      ∀ t ≥ a, y t ∈ safe S A D t ∧ 0 ≤ D.b (y t).1 :=
  h.exists_safe hreg hs hr (fun y _ _ t ht ↦ hu t ht (y t))
    (isForwardCompleteFrom_of_lipschitz hL hc z) hz

end PACBF

namespace RACBF

variable {D : Data E Z}

/-- Theorem 6.4 with an existence witness at the requested time and state.
Joint safety retains both chains, including the nonnegative auxiliary output. -/
theorem IsRACBFWith.exists_safe (h : IsRACBFWith S A D a) (hs : Signs D)
    (hu : ∀ y, IsSolutionFrom ((joint S A).closedLoop k) y a → y a ∈ safe S A D a →
      ∀ t ≥ a, k (t, y t) ∈ inputs S A D t (y t))
    (hex : HasSolutionFrom ((joint S A).closedLoop k) a z) (hz : z ∈ safe S A D a) :
    ∃ y, IsSolutionFrom ((joint S A).closedLoop k) y a ∧ y a = z ∧
      ∀ t ≥ a, y t ∈ safe S A D t ∧ 0 ≤ D.b (y t).1 := by
  obtain ⟨y, hy, he, hm⟩ := (h.forwardInvariant hs hu).exists_safe_solution hex hz
  exact ⟨y, hy, he, fun t ht ↦ ⟨hm t ht, (safe_outputs h.degree.pos (hm t ht)).2.2⟩⟩

/-- A sufficient closed-loop condition for all safe RACBF starts.
A Lipschitz bound on the selected control alone would not suffice. -/
theorem IsRACBFWith.exists_safe_of_lipschitz [CompleteSpace E] [CompleteSpace Z]
    (h : IsRACBFWith S A D a) (hs : Signs D)
    (hu : ∀ t ≥ a, ∀ y, k (t, y) ∈ inputs S A D t y)
    (hL : ∀ t ≥ a, LipschitzWith K (fun x ↦ (joint S A).closedLoop k (t, x)))
    (hc : ∀ x, ContinuousOn (fun t ↦ (joint S A).closedLoop k (t, x)) (Ici a))
    (hz : z ∈ safe S A D a) :
    ∃ y, IsSolutionFrom ((joint S A).closedLoop k) y a ∧ y a = z ∧
      ∀ t ≥ a, y t ∈ safe S A D t ∧ 0 ≤ D.b (y t).1 :=
  h.exists_safe hs (fun y _ _ t ht ↦ hu t ht (y t))
    (isForwardCompleteFrom_of_lipschitz hL hc z) hz

end RACBF

end SafeAutonomyCBF
