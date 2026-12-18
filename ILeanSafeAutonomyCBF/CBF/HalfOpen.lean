module

public import ILeanSafeAutonomyCBF.CBF.Interval
import Mathlib.Topology.Order.DenselyOrdered

set_option linter.style.header false

/-! # Barrier comparison up to a switch

On each shorter closed interval the usual comparison applies. At the
switch only the left limit of the state is used, never the new command.
-/

public section

open Set

namespace SafeAutonomyCBF

variable {a d : ℝ}

/-- A nonnegative margin extends to the right endpoint by its left limit.
A nonempty interval is essential when no initial value is prescribed. -/
theorem nonneg_endpoint_of_Ico {v : ℝ → ℝ} (had : a < d)
    (hl : ContinuousWithinAt v (Ico a d) d) (h : ∀ t ∈ Ico a d, 0 ≤ v t) :
    0 ≤ v d := by
  have hd : d ∈ closure (Ico a d) := by
    rw [closure_Ico had.ne]
    exact ⟨had.le, le_rfl⟩
  have hm : MapsTo v (Ico a d) (Ici 0) := fun t ht ↦ h t ht
  have hv := hl.mem_closure hd hm
  rw [isClosed_Ici.closure_eq] at hv
  exact hv

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {S : ControlAffineSystem E U}
  {b : E → ℝ} {α : ℝ → ℝ} {k : ℝ × E → U} {y : ℝ → E}

/-- The dynamics and barrier row are required only before the endpoint.
For a singleton the initial condition itself supplies the conclusion. -/
theorem IsSolutionOn.safe_of_cbf_Ico
    (hy : IsSolutionOn (S.closedLoop k) y (Ico a d))
    (hl : ContinuousWithinAt y (Ico a d) d) (hb : ContDiff ℝ 1 b)
    (hα : ∀ r : ℝ, r < 0 → α r ≤ 0) (ha : 0 ≤ b (y a))
    (hrow : ∀ t ∈ Ico a d, 0 ≤ S.cbfValue b α (y t) (k (t, y t))) :
    ∀ t ∈ Icc a d, 0 ≤ b (y t) := by
  have hpre (t : ℝ) (ht : t ∈ Ico a d) : 0 ≤ b (y t) := by
    have hsub : Icc a t ⊆ Ico a d := fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
    exact (hy.mono hsub).safe_of_cbf hb hα ha (fun s hs ↦ hrow s (hsub hs))
      t ⟨ht.1, le_rfl⟩
  intro t ht
  rcases ht.2.lt_or_eq with htd | rfl
  · exact hpre t ⟨ht.1, htd⟩
  rcases ht.1.lt_or_eq with hat | rfl
  · exact nonneg_endpoint_of_Ico (v := b ∘ y) hat
      (hb.continuous.continuousAt.comp_continuousWithinAt hl) hpre
  · exact ha

end SafeAutonomyCBF
