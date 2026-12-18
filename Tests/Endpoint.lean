module

import ILeanSafeAutonomyCBF.Synthesis.HeldEndpoint
import all Tests.Counterexamples.EndpointSwitch

/-! # P2-04. Algebraic implications, old interfaces and the switching instant -/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.SampledData

namespace EndpointTests

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {S : ControlAffineSystem E U}
  {b φ : E → ℝ} {α : ℕ → ℝ → ℝ} {n : ℕ} {β αf αu : ℝ → ℝ}
  {X : Set E} {lo : U} {a d γ : ℝ} {k : ℝ × E → U} {y : ℝ → E}

/-- FEAS-015, margin component. Neither the candidate nor dynamics are needed. -/
theorem first_algebra (hc : S.IsFeasibilityCorner b X lo) {z : E} (hz : z ∈ X)
    {u : U} (hu : u ∈ S.safeInputs b β z) : 0 ≤ S.feasibilityBarrier b β lo z :=
  (hc.feasible_iff hz).mp ⟨u, hu⟩

/-- FEAS-036 and the first projection of the input premise of FEAS-039. -/
theorem high_algebra (hc : S.IsFeasibilityCorner (S.autonomousPsi b α n) X lo)
    {z : E} (hz : z ∈ X) {u : U} {t : ℝ}
    (hu : u ∈ S.hocbfInputs (b ∘ Prod.snd) α (n + 1) (t, z)) :
    0 ≤ S.highFeasibilityBarrier b α n lo z :=
  (hc.high_iff hz t).mp ⟨u, hu⟩

/-- Even in the original hypothesis set, the candidate still needs comparison.
Here the margin is algebraic, with no residual identity or initial margin. -/
theorem split_candidate (hc : S.IsFeasibilityCorner b X lo)
    (hy : IsSolutionOn (S.closedLoop k) y (Icc a d)) (hX : ∀ t ∈ Icc a d, y t ∈ X)
    (hp : 0 ≤ φ (y a)) (hd : ContDiff ℝ 1 φ) (hu : ∀ r : ℝ, r < 0 → αu r ≤ 0)
    (hsel : ∀ t ∈ Icc a d, k (t, y t) ∈ S.safeInputs b β (y t) ∩ S.safeInputs φ αu (y t)) :
    ∀ t ∈ Icc a d, 0 ≤ φ (y t) ∧ 0 ≤ S.feasibilityBarrier b β lo (y t) :=
  fun t ht ↦ ⟨hy.safe_of_cbf hd hu hp (fun s h ↦ (hsel s h).2.2) t ht,
    first_algebra hc (hX t ht) (hsel t ht).1⟩

/-- Recover the original FEAS-015 via the two numerical comparisons. -/
theorem recover_first (h : S.CandidateConditions b β lo αf X φ γ)
    (hc : S.IsFeasibilityCorner b X lo)
    (hy : IsSolutionOn (S.closedLoop k) y (Icc a d))
    (hX : ∀ t ∈ Icc a d, y t ∈ X)
    (hi : (S.safeInputs b β (y a)).Nonempty) (hp : 0 ≤ φ (y a))
    (hs : ContDiff ℝ 1 (S.feasibilityBarrier b β lo)) (hd : ContDiff ℝ 1 φ)
    (hn : ∀ r : ℝ, r < 0 → αf r ≤ 0) (hu : ∀ r : ℝ, r < 0 → αu r ≤ 0)
    (hsel : ∀ t ∈ Icc a d, k (t, y t) ∈ S.safeInputs b β (y t) ∩ S.safeInputs φ αu (y t)) :
    ∀ t ∈ Icc a d, 0 ≤ φ (y t) ∧ 0 ≤ S.feasibilityBarrier b β lo (y t) := by
  intro t ht
  have ha := left_mem_Icc.mpr (ht.1.trans ht.2)
  have hl := (hy d (right_mem_Icc.mpr (ht.1.trans ht.2))).continuousWithinAt
  have hnew := preserve_of_values_Ico hc.1 (hy.mono Ico_subset_Icc_self)
    (hl.mono Ico_subset_Icc_self) (fun s h' ↦ h.residual _ (hX s (Ico_subset_Icc_self h')) _)
    ((hc.feasible_iff (hX a ha)).mp hi) hp hs hd hn hu
    (fun s h' ↦ (hsel s (Ico_subset_Icc_self h')).1.2)
    (fun s h' ↦ (hsel s (Ico_subset_Icc_self h')).2.2) t ht
  exact ⟨hnew.1, hnew.2.1⟩

/-- Recover FEAS-036 without passing admissibility of the driver to comparison. -/
theorem recover_direct
    (hc : S.IsFeasibilityCorner (S.autonomousPsi b α n) X lo)
    (hy : IsSolutionOn (S.closedLoop k) y (Icc a d)) (hX : ∀ t ∈ Icc a d, y t ∈ X)
    (hi : (S.hocbfInputs (b ∘ Prod.snd) α (n + 1) (a, y a)).Nonempty)
    (hs : ContDiff ℝ 1 (S.highFeasibilityBarrier b α n lo))
    (hn : ∀ r : ℝ, r < 0 → αf r ≤ 0)
    (hh : ∀ t ∈ Icc a d, k (t, y t) ∈ S.hocbfInputs (b ∘ Prod.snd) α (n + 1) (t, y t))
    (hr : ∀ t ∈ Icc a d, 0 ≤ S.highFeasibilityResidual b α n lo αf (y t) (k (t, y t))) :
    ∀ t ∈ Icc a d, 0 ≤ S.highFeasibilityBarrier b α n lo (y t) := by
  intro t ht
  have ha := left_mem_Icc.mpr (ht.1.trans ht.2)
  exact (highBarrier_of_values hc.1 hy ((hc.high_iff (hX a ha) a).mp hi)
    hs hn (fun s h ↦ (hh s h).2) hr t ht).1

/-- Recover FEAS-039 using the old rows only before the endpoint. -/
theorem recover_candidate
    (h : S.CandidateConditions (S.autonomousPsi b α n) (α n) lo αf X φ γ)
    (hc : S.IsFeasibilityCorner (S.autonomousPsi b α n) X lo)
    (hy : IsSolutionOn (S.closedLoop k) y (Icc a d)) (hX : ∀ t ∈ Icc a d, y t ∈ X)
    (hi : (S.hocbfInputs (b ∘ Prod.snd) α (n + 1) (a, y a)).Nonempty)
    (hp : 0 ≤ φ (y a)) (hs : ContDiff ℝ 1 (S.highFeasibilityBarrier b α n lo))
    (hd : ContDiff ℝ 1 φ)
    (hn : ∀ r : ℝ, r < 0 → αf r ≤ 0) (hu : ∀ r : ℝ, r < 0 → αu r ≤ 0)
    (hsel : ∀ t ∈ Icc a d, k (t, y t) ∈ S.hocbfInputs (b ∘ Prod.snd) α (n + 1) (t, y t) ∩
      S.safeInputs φ αu (y t)) :
    ∀ t ∈ Icc a d, 0 ≤ φ (y t) ∧ 0 ≤ S.highFeasibilityBarrier b α n lo (y t) := by
  intro t ht
  have ha := left_mem_Icc.mpr (ht.1.trans ht.2)
  have hl := (hy d (right_mem_Icc.mpr (ht.1.trans ht.2))).continuousWithinAt
  have hnew := h.high_preserve_of_values_Ico hc.1 (hy.mono Ico_subset_Icc_self)
    (hl.mono Ico_subset_Icc_self) (fun s h' ↦ hX s (Ico_subset_Icc_self h'))
    ((hc.high_iff (hX a ha) a).mp hi) hp hs hd hn hu
    (fun s h' ↦ (hsel s (Ico_subset_Icc_self h')).1.2)
    (fun s h' ↦ (hsel s (Ico_subset_Icc_self h')).2.2) t ht
  exact ⟨hnew.1, hnew.2.1⟩

/-- Reuse a P2-03 certificate via its active signal, without equating
the new control at the endpoint to the previous held command. -/
theorem high_from_certificate {τ : Schedule} {u : ℕ → U} {x : ℕ → ℝ → E} {i : ℕ}
    (hx : IsHeldExecution τ S u x) (hlo : lo ∈ S.inputs)
    (h : S.IsCertifiedHoldOn (S.highFeasibilityBarrier b α n lo) αf X
      (τ.tick i) (τ.tick (i + 1)) (u i) (τ.stitch x))
    (hi : 0 ≤ S.highFeasibilityBarrier b α n lo (τ.stitch x (τ.tick i)))
    (hs : ContDiff ℝ 1 (S.highFeasibilityBarrier b α n lo))
    (hn : ∀ r : ℝ, r < 0 → αf r ≤ 0) :
    lo ∈ S.hocbfInputs (b ∘ Prod.snd) α (n + 1) (τ.tick (i + 1), τ.stitch x (τ.tick (i + 1))) :=
  (hx.high_feasible_of_hold_Ico i hlo hi hs hn (fun _ ht ↦
    (Schedule.hold_mem_of_certified (u := u) h ht).2) _ (right_mem_Icc.mpr h.lt.le)).2

open FeasibilityStepTests Counterexamples.EndpointSwitch in
theorem held_switch :
    0 ∈ P.sys.safeInputs P.b D.α (Counterexamples.EndpointSwitch.y 1) ∧
      v 1 ∉ P.sys.safeInputs P.b D.α (Counterexamples.EndpointSwitch.y 1) := by
  have hc : P.sys.IsCertifiedHoldOn B id FeasibilityStepTests.X
      (clock.tick 0) (clock.tick (0 + 1)) (command 0) (clock.stitch pieces) := by
    simpa [tick, command, Counterexamples.EndpointSwitch.y] using certified_first
  have hi : 0 ≤ B (clock.stitch pieces (clock.tick 0)) := by
    rw [level, held.execution.stitch_eq (n := 0) (left_mem_Icc.mpr hc.lt.le)]
    exact le_rfl
  have hs : ContDiff ℝ 1 B := by rw [level]; exact contDiff_id
  have hf := held.feasible_of_hold_Ico (b := P.b) (β := D.α) (αf := id) 0 corner.1 hi hs
    (fun _ h ↦ h.le) (fun _ ht ↦ (Schedule.hold_mem_of_certified (u := command) hc ht).2)
  exact ⟨(hf 1 (by simp [tick])).2, switch.2.2⟩

end EndpointTests
