module

public import ILeanSafeAutonomyCBF.Feasibility.Existence
public import ILeanSafeAutonomyCBF.Learning.CertifiedRegion

set_option linter.style.header false

/-!
# Theorem 5.1 with actual solutions and fixed-horizon restarts

There are two independent routes. One uses existence from feasible starts
and a common input along every global solution. The other constructs a
single global solution from uniformly long local segments satisfying the
learned inequalities. Neither route assumes that the desired restarts
already exist along the evolution.
-/

@[expose] public section

open Set

namespace SafeAutonomyCBF.Learning.StateClassifier

variable {E U J ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  {C : StateClassifier E J} {P : OCP E U ι} {k : ℝ × E → U}

/-- Along a single actual solution from the requested state, retain
the higher levels, the common input and the witnesses for every restart.
Only the feasible starts need to admit solutions. -/
theorem Regular.exists_restarts_of_exact (h : C.Regular P.sys) (he : C.Exact P.feasibleStarts)
    (hinit : ∀ z ∈ P.feasibleStarts, ∀ j i, 0 < i → i < C.order j →
      0 ≤ P.sys.autonomousPsi (C.H j) (C.gain j) i z)
    (hu : ∀ y, IsSolution (P.sys.closedLoop k) y → y 0 ∈ P.feasibleStarts →
      ∀ s ≥ 0, k (s, y s) ∈ C.jointInputs P.sys (y s))
    (hc : IsForwardCompleteOn (P.sys.closedLoop k) P.feasibleStarts)
    {z : E} (hz : z ∈ P.feasibleStarts) :
    ∃ x, IsSolution (P.sys.closedLoop k) x ∧ x 0 = z ∧
      ∀ t ≥ 0, x t ∈ C.core P.sys ∧ k (t, x t) ∈ C.jointInputs P.sys (x t) ∧
        ∃ y u, ({ P with initial := x t } : OCP E U ι).Feasible y u := by
  have hi := h.forwardInvariant_of_exact he hinit hu
  obtain ⟨x, hx, h0, hr⟩ := (P.exists_restarts_iff k hi).mpr hc z hz
  refine ⟨x, hx, h0, fun t ht ↦ ⟨?_, hu x hx (h0.symm ▸ hz) t ht, hr t ht⟩⟩
  rw [h.core_eq_of_exact he hinit]
  exact hr t ht

/-- A constructive alternative on the certified core. Only one segment
per starting time and core state must satisfy the row. Its endpoint is
proved to be in the core by the finite-interval theorem. The resulting
existence claim does not quantify over all solutions of a nonunique field. -/
theorem Regular.exists_restarts_of_uniform_step (h : C.Regular P.sys)
    (hs : C.Sound P.feasibleStarts) {δ : ℝ} (hδ : 0 < δ)
    (hstep : ∀ a ≥ 0, ∀ z ∈ C.core P.sys,
      ∃ x, IsSolutionOn (P.sys.closedLoop k) x (Icc a (a + δ)) ∧ x a = z ∧
        ∀ t ∈ Icc a (a + δ), k (t, x t) ∈ C.jointInputs P.sys (x t))
    {z : E} (hz : z ∈ C.core P.sys) :
    ∃ x, IsSolution (P.sys.closedLoop k) x ∧ x 0 = z ∧
      ∀ t ≥ 0, x t ∈ C.core P.sys ∧ k (t, x t) ∈ C.jointInputs P.sys (x t) ∧
        ∃ y u, ({ P with initial := x t } : OCP E U ι).Feasible y u := by
  have step (a : ℝ) (ha : 0 ≤ a) (w : E) (hw : w ∈ C.core P.sys) :
      ∃ x, IsSolutionOn (P.sys.closedLoop k) x (Icc a (a + δ)) ∧ x a = w ∧
        ∀ t ∈ Icc a (a + δ), x t ∈ C.core P.sys ∧ k (t, x t) ∈ C.jointInputs P.sys (x t) := by
    obtain ⟨x, hx, he, hu⟩ := hstep a ha w hw
    have hi := h.core_on ha hx (he.symm ▸ hw) hu
    exact ⟨x, hx, he, fun t ht ↦ ⟨hi t ht, hu t ht⟩⟩
  obtain ⟨x, hx, he, hp⟩ := exists_solutionFrom_of_uniform_step
    (Q := fun t w ↦ k (t, w) ∈ C.jointInputs P.sys w) hδ step hz
  exact ⟨x, hx, he, fun t ht ↦ ⟨(hp t ht).1, (hp t ht).2,
    hs (C.core_subset P.sys (hp t ht).1)⟩⟩

end SafeAutonomyCBF.Learning.StateClassifier
