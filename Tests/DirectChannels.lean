module

import Examples.DirectChannels

/-! # Direct-channel tests for Definition 3.5

A single bad witness does not refute an existential statement. For the
one-dimensional decision space the same plant excludes *every* lift pair.
-/

open Set SafeAutonomyCBF Examples.IntegralBarrier Examples.DirectChannels

namespace ChannelPreservationTests

noncomputable section

/-- A linear map from one scalar cannot hit both independent physical axes. -/
theorem strict (a : ℝ) :
    sys.IsIHOCBF ℝ ℝ ℝ Prod.fst univ dirs 2 a ∧
      ¬ sys.IsChannelPreservingIHOCBF ℝ ℝ ℝ Prod.fst univ dirs 2 a := by
  refine ⟨original (ContinuousLinearMap.inl ℝ ℝ ℝ) ⟨1, rfl⟩ a, ?_⟩
  rintro ⟨_, W', _, e, _, _, _, _, _, _, _, hp⟩
  have h0 : W'.R (e false) = ((1, 0), 0) := hp.reconstruct false
  have h1 : W'.R (e true) = ((0, 1), 0) := hp.reconstruct true
  have he : e true • W'.R (e false) = e false • W'.R (e true) := by
    rw [← map_smul, ← map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  rw [h0, h1] at he
  have hz : e true = 0 := by simpa using congrArg (fun x : Input ↦ x.1.1) he
  rw [hz, map_zero] at h1
  exact zero_ne_one (congrArg (fun x : Input ↦ x.1.2) h1 : (0 : ℝ) = 1)

example (a : ℝ) : sys.IsIHOCBF ℝ Plane ℝ Prod.fst univ dirs 2 a :=
  (standard a).toIsIHOCBF

example (j : Bool) (n : Plane) (z c : ℝ) :
    (extn retained).R (n + c • axis j) + (extn retained).J z =
      (extn retained).R n + (extn retained).J z + c • dirs (.inl j) :=
  preserves.reconstruct_add j n z c

example (j : Bool) (a : ℝ) :
    (extn retained).system.HasChannelDegreeOn (Prod.fst ∘ Prod.fst) univ (axis j, 0) 2 :=
  preserves.channelDegree (cert retained ⟨(1, 0), rfl⟩ a) j

example (j : Bool) (t : ℝ) (y : Plane × ℝ) :
    (extn retained).system.timeLieG ((extn retained).system.hocbfPsi out gains 0)
      (t, y) (axis j, 0) = 0 ∧
    (extn retained).system.timeLieG ((extn retained).system.hocbfPsi out gains 1)
      (t, y) (axis j, 0) ≠ 0 := by
  have h {i : ℕ} (hi : i < 2) :=
    preserves.recursive_ne_zero_iff (cert retained ⟨(1, 0), rfl⟩ t) j le_rfl y hi
  exact ⟨Classical.byContradiction fun hn ↦ (by decide : (0 : ℕ) + 1 ≠ 2)
    ((h (i := 0) (by decide)).mp hn), (h (i := 1) (by decide)).mpr rfl⟩

example (j : Bool) (t : ℝ) (y : Plane × ℝ) (n : Plane) (v : ℝ) :
    (extn retained).system.hocbfValue out gains 2 (t, y) (n + (1 : ℝ) • axis j, v) ≠
      (extn retained).system.hocbfValue out gains 2 (t, y) (n + (0 : ℝ) • axis j, v) :=
  preserves.value_ne (cert retained ⟨(1, 0), rfl⟩ t) j le_rfl y n v one_ne_zero

example (j : Bool) (t : ℝ) (y : Plane × ℝ) :
    ∃ c : ℝ, (0 + c • axis j, (feedback (t, y)).2) ∈ (extn retained).domain (t, y) ∧
      (extn retained).system.hocbfValue out gains 2 (t, y) (0 + c • axis j, (feedback (t, y)).2) ≠
        (extn retained).system.hocbfValue out gains 2 (t, y) (0, (feedback (t, y)).2) :=
  preserves.exists_domain_variation (cert retained ⟨(1, 0), rfl⟩ t) j le_rfl y
    (n := 0) (v := (feedback (t, y)).2) ⟨mem_univ _, (selection (t, y)).1.2⟩
    ⟨1, one_ne_zero, mem_univ _⟩

/-- Same physical reconstruction and input rows, but the second direct
decision is fixed. The step hypothesis cannot be read off from the rows. -/
def restricted : IntegralExtension sys ℝ Plane ℝ Unit :=
  { extn retained with
    direct := univ ×ˢ {0}
    closed := isClosed_univ.prod isClosed_singleton
    admissible n _ z hz := (extn retained).admissible n (mem_univ _) z hz }

theorem restricted_cert (a : ℝ) : restricted.IsIHOCBFWith Prod.fst gains 2 a := by
  have h := chain_for retained a
  refine IntegralExtension.isIHOCBFWith_of_inputs
    ⟨⟨h.degree.nonempty, h.degree.pos, ?_, ?_, h.degree.leading⟩, h.smooth,
      h.gain, h.regular, h.lower, h.last⟩
    (Examples.IntegralBounds.bounds_chain 0 1 a) (fun _ ↦ Nat.lt_succ_self 1) ?_
  · intro i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact h.degree.smooth 0 hi
    · exact h.degree.smooth 1 hi
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact h.degree.lower 0 hi
  intro t _ y _
  let w : Point := (t, y)
  refine ⟨(((feedback w).1, 0), (feedback w).2),
    ⟨⟨mem_univ _, rfl⟩, (selection w).1.2⟩, ?_⟩
  change 0 ≤ (extn retained).system.hocbfValue out gains 2 w (((feedback w).1, 0), (feedback w).2)
  rw [actual_value]
  change 0 ≤ (feedback w).1 + 0 + (feedback w).2 + 2 * (w.2.1.2 + w.2.2) + w.2.1.1
  rw [add_zero, ← value w (feedback w)]
  exact (selection w).2

theorem no_step (a : ℝ) :
    restricted.IsIHOCBFWith Prod.fst gains 2 a ∧
    restricted.PreservesDirectChannels Prod.fst (fun j ↦ dirs (.inl j)) axis 2 ∧
    ∀ n ∈ restricted.direct, ¬ ∃ c : ℝ, c ≠ 0 ∧ n + c • axis true ∈ restricted.direct := by
  refine ⟨restricted_cert a, ⟨preserves.reconstruct, preserves.leading⟩, ?_⟩
  rintro n hn ⟨c, hc, he⟩
  have h0 : n.2 = 0 := hn.2
  have h1 : n.2 + c * 1 = 0 := he.2
  exact hc (by simpa [h0] using h1)

end
end ChannelPreservationTests
