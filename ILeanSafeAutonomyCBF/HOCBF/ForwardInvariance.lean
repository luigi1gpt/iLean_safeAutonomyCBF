module

public import ILeanSafeAutonomyCBF.HOCBF.Book

set_option linter.style.header false

/-!
# Controlled high order invariance (Theorem 3.2)

The last derivative is evaluated at the actual control along the solution.
A pointwise supremum on the intersection cannot replace this condition.
The proofs quantify over existing solutions and also apply to time signals
by taking k (t, z) = u t. No derivative of k is taken.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.ControlAffineSystem

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

variable {S : ControlAffineSystem E U} {b : ℝ × E → ℝ} {α : ℕ → ℝ → ℝ}
  {i m : ℕ} {a t : ℝ} {z : E} {p : ℝ × E} {u : U}
variable {x : ℝ → E} {k : ℝ × E → U} {d : ℝ}

/-- Chain rule along a closed-loop trajectory. At every constrained level
the input acts through a continuous linear map. -/
theorem HasHOCBFChain.hasDerivWithinAt (h : S.HasHOCBFChain b α m a) {T : Set ℝ}
    (hx : IsSolutionOn (S.closedLoop k) x T) (hi : i < m) (ht : t ∈ T) (hat : a ≤ t) :
    HasDerivWithinAt (fun s ↦ S.hocbfPsi b α i (s, x s))
      (S.hocbfPsi b α (i + 1) (t, x t) + S.timeLieG (S.hocbfPsi b α i) (t, x t) (k (t, x t))
        - α i (S.hocbfPsi b α i (t, x t))) T t := by
  have hb := h.regular i hi t hat (x t)
  have hd := hx.hasDerivWithinAt_totalDerivative ht hb
  rw [totalDerivative_closedLoop k hb] at hd
  rw [hocbfPsi_succ, add_right_comm, add_sub_cancel_right]
  exact hd

/-- Control cancels strictly before the last step. -/
theorem HasHOCBFChain.hasDerivWithinAt_lower (h : S.HasHOCBFChain b α m a) {T : Set ℝ}
    (hx : IsSolutionOn (S.closedLoop k) x T) (hi : i + 1 < m) (ht : t ∈ T) (hat : a ≤ t) :
    HasDerivWithinAt (fun s ↦ S.hocbfPsi b α i (s, x s))
      (S.hocbfPsi b α (i + 1) (t, x t) - α i (S.hocbfPsi b α i (t, x t))) T t := by
  have hd := h.hasDerivWithinAt hx (Nat.lt_of_succ_lt hi) ht hat
  rwa [h.lower i hi t hat, zero_apply, add_zero] at hd

/-- The last derivative plus its gain equals the recursive control constraint. -/
theorem HasHOCBFChain.hasDerivWithinAt_last (h : S.HasHOCBFChain b α m a) {T : Set ℝ}
    (hx : IsSolutionOn (S.closedLoop k) x T) (ht : t ∈ T) (hat : a ≤ t) :
    HasDerivWithinAt (fun s ↦ S.hocbfPsi b α (m - 1) (s, x s))
      (S.hocbfValue b α m (t, x t) (k (t, x t)) -
        α (m - 1) (S.hocbfPsi b α (m - 1) (t, x t))) T t := by
  have hm := h.degree.pos
  have hd := h.hasDerivWithinAt hx (show m - 1 < m by omega) ht hat
  rw [Nat.sub_add_cancel hm] at hd
  exact hd

/-- Finite-interval safety. Beyond the intersection the true inequality
is needed only where the last constrained level is negative. -/
theorem HasHOCBFChain.mem_on (h : S.HasHOCBFChain b α m a) (hat : a ≤ t)
    (hx : IsSolutionOn (S.closedLoop k) x (Icc t d)) (ht : x t ∈ S.hocbfRegion b α m t)
    (hsign : ∀ i < m, ∀ s ∈ Icc t d, S.hocbfPsi b α i (s, x s) < 0 →
      α i (S.hocbfPsi b α i (s, x s)) ≤ 0)
    (htop : ∀ s ∈ Icc t d, S.hocbfPsi b α (m - 1) (s, x s) < 0 →
      0 ≤ S.hocbfValue b α m (s, x s) (k (s, x s))) :
    ∀ s ∈ Icc t d, x s ∈ S.hocbfRegion b α m s := by
  let y := fun i s ↦ if i < m then S.hocbfPsi b α i (s, x s)
    else S.hocbfValue b α m (s, x s) (k (s, x s))
  have hm := h.degree.pos
  have hd : ∀ i < m, ∀ s ∈ Icc t d,
      HasDerivWithinAt (y i) (y (i + 1) s - α i (y i s)) (Icc t d) s := by
    intro i hi s hs
    by_cases hl : i + 1 < m
    · simpa only [y, ite_eq_left hi, ite_eq_left hl] using
        h.hasDerivWithinAt_lower hx hl hs (hat.trans hs.1)
    · simp only [y, ite_eq_left hi, ite_eq_right hl]
      rw [show i = m - 1 by omega]
      exact h.hasDerivWithinAt_last hx hs (hat.trans hs.1)
  have hall := hobf_chain_nonneg_of_top_on_neg hd
    (fun i hi ↦ by simpa only [y, ite_eq_left hi] using mem_hocbfRegion_iff.mp ht i hi)
    (fun i hi s hs ↦ by simpa only [y, ite_eq_left hi] using hsign i hi s hs)
    (fun s hs ↦ by
      simpa only [y, ite_eq_left (show m - 1 < m by omega), ite_eq_right (lt_irrefl m)] using
        htop s hs)
  intro s hs
  apply mem_hocbfRegion_iff.mpr
  intro i hi
  simpa only [y, ite_eq_left hi] using hall i hi s hs

/-- Corrected Theorem 3.2 with actual selections along every safe-start
solution and sign-preserving extensions of the gains. -/
theorem HasHOCBFChain.forwardInvariant (h : S.HasHOCBFChain b α m a)
    (hsign : ∀ i < m, ∀ r < (0 : ℝ), α i r ≤ 0)
    (hsel : ∀ x, IsSolutionFrom (S.closedLoop k) x a → x a ∈ S.hocbfRegion b α m a →
      ∀ s ≥ a, k (s, x s) ∈ S.hocbfInputs b α m (s, x s)) :
    IsTimeVaryingInvariantFrom (S.closedLoop k) (S.hocbfRegion b α m) a := by
  intro x hx ha d hd
  exact h.mem_on le_rfl (IsSolutionOn.mono (T := Ici a) hx Icc_subset_Ici_self) ha
    (fun i hi _ _ ↦ hsign i hi _) (fun s hs _ ↦ (hsel x hx ha s hs.1).2) d (right_mem_Icc.mpr hd)

/-- A feedback satisfying the recursive constraint everywhere suffices. -/
theorem HasHOCBFChain.forwardInvariant_of_feedback (h : S.HasHOCBFChain b α m a)
    (hsign : ∀ i < m, ∀ r < (0 : ℝ), α i r ≤ 0)
    (hsel : ∀ t ≥ a, ∀ z, k (t, z) ∈ S.hocbfInputs b α m (t, z)) :
    IsTimeVaryingInvariantFrom (S.closedLoop k) (S.hocbfRegion b α m) a :=
  h.forwardInvariant hsign (fun _ _ _ t ht ↦ hsel t ht _)

/-- If the feedback already satisfies the recursive constraint throughout
the intersection, safety is equivalent to satisfaction along entire
safe-start solutions. This does not assume that those solutions exist. -/
theorem HasHOCBFChain.forwardInvariant_iff_along (h : S.HasHOCBFChain b α m a)
    (hsign : ∀ i < m, ∀ r < (0 : ℝ), α i r ≤ 0)
    (hsel : ∀ t ≥ a, ∀ z ∈ S.hocbfRegion b α m t, k (t, z) ∈ S.hocbfInputs b α m (t, z)) :
    IsTimeVaryingInvariantFrom (S.closedLoop k) (S.hocbfRegion b α m) a ↔
      ∀ x, IsSolutionFrom (S.closedLoop k) x a → x a ∈ S.hocbfRegion b α m a →
        ∀ s ≥ a, k (s, x s) ∈ S.hocbfInputs b α m (s, x s) :=
  ⟨fun hinv x hx ha s hs ↦ hsel s hs _ (hinv x hx ha s hs), h.forwardInvariant hsign⟩

/-- A sufficient repair retaining (3.7). The printed value must be a
lower bound for the full value along the selected controls. -/
theorem IsBookHOCBFWith.forwardInvariant_of_le (h : S.IsBookHOCBFWith b α m a)
    (hsign : ∀ i < m, ∀ r < (0 : ℝ), α i r ≤ 0)
    (hsel : ∀ x, IsSolutionFrom (S.closedLoop k) x a → x a ∈ S.hocbfRegion b α m a →
      ∀ s ≥ a, k (s, x s) ∈ S.bookInputs b α m (s, x s))
    (hle : ∀ x, IsSolutionFrom (S.closedLoop k) x a → x a ∈ S.hocbfRegion b α m a →
      ∀ s ≥ a, S.bookValue b α m (s, x s) (k (s, x s)) ≤
        S.hocbfValue b α m (s, x s) (k (s, x s))) :
    IsTimeVaryingInvariantFrom (S.closedLoop k) (S.hocbfRegion b α m) a := by
  apply h.chain.forwardInvariant hsign
  intro x hx ha s hs
  obtain ⟨hu, hv⟩ := hsel x hx ha s hs
  exact ⟨hu, hv.trans (hle x hx ha s hs)⟩

/-- Theorem 3.2 for state outputs. Differentiability of the gain terms
allows expansion at every order. The relative degree and final row come
from the certificate. The applied controller satisfies (3.7) along solutions. -/
theorem IsBookHOCBFWith.forwardInvariant_autonomous {c : E → ℝ}
    (h : S.IsBookHOCBFWith (c ∘ Prod.snd) α m a)
    (hsign : ∀ i < m, ∀ r < (0 : ℝ), α i r ≤ 0)
    (hsel : ∀ x, IsSolutionFrom (S.closedLoop k) x a →
      x a ∈ S.hocbfRegion (c ∘ Prod.snd) α m a →
      ∀ s ≥ a, k (s, x s) ∈ S.bookInputs (c ∘ Prod.snd) α m (s, x s)) :
    IsTimeVaryingInvariantFrom (S.closedLoop k) (S.hocbfRegion (c ∘ Prod.snd) α m) a := by
  have hdeg := hasTimeRelativeDegreeOn_autonomous_iff.mp h.chain.degree
  have hc : ∀ j < m, Differentiable ℝ (S.iteratedLieF c j) :=
    fun j hj z ↦ hdeg.smooth j hj z ⟨(a, z), ⟨le_rfl, mem_univ _⟩, rfl⟩
  have ha : ∀ i j, i + j + 1 < m →
      Differentiable ℝ (S.iteratedLieF (α i ∘ S.autonomousPsi c α i) j) := by
    intro i j hij z
    have hg := (h.regular.gains i (by omega) j (by omega) a le_rfl z).1
    rw [hocbfPsi_autonomous] at hg
    exact hg
  apply h.forwardInvariant_of_le hsign hsel
  intro x _ _ s hs
  apply le_of_eq
  symm
  apply hocbfValue_autonomous_eq_bookValue hc ha _ hdeg.pos
  rw [h.chain.last s hs, iteratedTotalF_autonomous]
  rfl

/-- Equation (3.7) along *every* solution starting in the intersection.
There is no restriction to times when the solution is still inside.
This condition makes no assertion that a solution exists. -/
def SatisfiesBookInputsFrom (S : ControlAffineSystem E U) (b : ℝ × E → ℝ)
    (α : ℕ → ℝ → ℝ) (m : ℕ) (a : ℝ) (k : ℝ × E → U) : Prop :=
  ∀ x, IsSolutionFrom (S.closedLoop k) x a → x a ∈ S.hocbfRegion b α m a →
    ∀ s ≥ a, k (s, x s) ∈ S.bookInputs b α m (s, x s)

/-- Pointwise satisfaction on the entire state space includes the part
of a trajectory after an exit from the intersection. -/
theorem satisfiesBookInputsFrom_of_forall
    (h : ∀ s ≥ a, ∀ z, k (s, z) ∈ S.bookInputs b α m (s, z)) :
    S.SatisfiesBookInputsFrom b α m a k :=
  fun _ _ _ s hs ↦ h s hs _

/-- Locate a disagreement on the same solution, no later than the observed
exit. In particular the comparison in `forwardInvariant_of_le` fails there. -/
theorem IsBookHOCBFWith.exists_mismatch_of_exit (h : S.IsBookHOCBFWith b α m a)
    (hsign : ∀ i < m, ∀ r < (0 : ℝ), α i r ≤ 0)
    (hsel : S.SatisfiesBookInputsFrom b α m a k)
    (hx : IsSolutionFrom (S.closedLoop k) x a) (ha : x a ∈ S.hocbfRegion b α m a)
    (hd : a ≤ d) (hout : x d ∉ S.hocbfRegion b α m d) :
    ∃ s ∈ Icc a d, S.hocbfPsi b α (m - 1) (s, x s) < 0 ∧
      0 ≤ S.bookValue b α m (s, x s) (k (s, x s)) ∧
      S.hocbfValue b α m (s, x s) (k (s, x s)) < 0 := by
  by_contra hn
  apply hout
  refine h.chain.mem_on le_rfl (IsSolutionOn.mono (T := Ici a) hx Icc_subset_Ici_self)
    ha (fun i hi _ _ ↦ hsign i hi _) ?_ d (right_mem_Icc.mpr hd)
  intro s hs hneg
  exact le_of_not_gt fun hv ↦ hn ⟨s, hs, hneg, (hsel x hx ha s hs.1).2, hv⟩

end SafeAutonomyCBF.ControlAffineSystem
