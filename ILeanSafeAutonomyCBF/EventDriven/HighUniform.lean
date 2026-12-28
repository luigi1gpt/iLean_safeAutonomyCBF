module

public import ILeanSafeAutonomyCBF.EventDriven.HighProgram
public import ILeanSafeAutonomyCBF.EventDriven.HighSafety

set_option linter.style.header false

/-!
# Certifying the lower recursion before a high-order decision

The monitor box omits the very safety predicates that the hold theorem
will establish. It contains independent values for every error derivative.
Uniformity over this box is stronger than consistency along one execution.
-/

@[expose] public noncomputable section

open Set SafeAutonomyCBF.ModelMatching

namespace SafeAutonomyCBF.EventDriven

variable {E U ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {m : ℕ}
  {P : HighData E U ι κ m} {D : Set U} {q : Jet E m × E}
  {x y : ℝ → E} {a b : ℝ} {F : E → U → E}

namespace HighData

/-- The part of (7.23) independent of the constrained levels. -/
def monitorBox (P : HighData E U ι κ m) : Set (Jet E m × E) :=
  {p | p.1.1 ∈ modelBox P.c P.X P.center P.s ∧
    (∀ i, |P.c i (errorZero p.1)| ≤ P.w i) ∧
    (∀ k : Fin m, 0 < k.val → ∀ i, |P.c i (p.1.2 k)| ≤ P.v k.val i) ∧
    ∀ i, |P.c i p.2| ≤ P.v m i}

theorem mem_points_iff_box_safe :
    q ∈ P.points ↔ q ∈ P.monitorBox ∧ P.Safe q.1 :=
  ⟨fun ⟨hy, hw, hv, hs, hd⟩ ↦ ⟨⟨hy, hw, hv, hd⟩, hs⟩,
    fun ⟨⟨hy, hw, hv, hd⟩, hs⟩ ↦ ⟨hy, hw, hv, hs, hd⟩⟩

/-- The monitor proves membership on its own, including the highest order. -/
theorem mem_monitorBox {T : Set ℝ} {t : ℝ} (hm : 0 < m) (hy : y t ∈ P.X)
    (hc : P.center = y a) (hw : (highObserve (m := m) P.c x y T a P.w P.v P.s).Within t) :
    (jetAt m x y T t, iteratedDerivWithin m (stateError x y) T t) ∈ P.monitorBox := by
  obtain ⟨hw, hv, hb⟩ := (within_highObserve_iff hy).mp hw
  refine ⟨?_, ?_, fun k hk ↦ hv k.val hk k.isLt.le, hv m hm le_rfl⟩
  · rw [hc]
    exact hb
  · simpa only [errorZero_jetAt hm] using hw

/-- Every candidate must use its own physical command in the lower identities. -/
def UniformOn (P : HighData E U ι κ m) (D : Set U) : Prop :=
  ∀ u ∈ D, ∀ p ∈ P.monitorBox, P.Consistent p.1 u p.2

/-- A local drift recursion. No identity above the constrained levels is needed. -/
structure DriftOn (P : HighData E U ι κ m) : Prop where
  root : ∀ p ∈ P.monitorBox, P.level 0 p.1 = P.b (p.1.1 + errorZero p.1)
  smooth : ∀ p ∈ P.monitorBox, ∀ i < m, DifferentiableAt ℝ (P.level i) p.1
  step : ∀ p ∈ P.monitorBox, ∀ i, i + 1 < m →
    P.level (i + 1) p.1 =
      fderiv ℝ (P.level i) p.1 (P.driftVec p.1) + P.α i (P.level i p.1)

theorem DriftOn.of_tower (hm : 0 < m) (hl : ∀ i < m, P.level i = P.tower i)
    (hs : ∀ p ∈ P.monitorBox, ∀ i < m, DifferentiableAt ℝ (P.level i) p.1) :
    P.DriftOn := by
  refine ⟨fun p _ ↦ ?_, hs, fun p _ i hi ↦ ?_⟩
  · rw [hl 0 hm, tower]
  · rw [hl (i + 1) hi, tower, hl i (by omega)]

/-- For drift-generated levels the omitted sum must vanish, and this suffices. -/
theorem DriftOn.uniformOn_iff_cancel (h : P.DriftOn) :
    P.UniformOn D ↔ ∀ u ∈ D, ∀ p ∈ P.monitorBox, ∀ i, i + 1 < m →
      fderiv ℝ (P.level i) p.1 (P.inputVec p.1 u + injectLast E m p.2) = 0 := by
  constructor
  · intro hu u hv p hq i hi
    have hl := (hu u hv p hq).lower i hi
    rw [h.step p hq i hi, velocity, add_assoc, map_add, add_left_inj] at hl
    exact (add_eq_left.mp hl.symm)
  · intro hz u hv p hq
    refine ⟨h.root p hq, h.smooth p hq, fun i hi ↦ ?_⟩
    rw [h.step p hq i hi, velocity, add_assoc, map_add, hz u hv p hq i hi, add_zero]

/-- The independent highest-error slot can be set to zero without changing
the jet. Thus cancellation on the entire box forces separate cancellation. -/
theorem DriftOn.uniformOn_iff_separate (h : P.DriftOn) :
    P.UniformOn D ↔ ∀ u ∈ D, ∀ p ∈ P.monitorBox, ∀ i, i + 1 < m →
      fderiv ℝ (P.level i) p.1 (P.inputVec p.1 u) = 0 ∧
      fderiv ℝ (P.level i) p.1 (injectLast E m p.2) = 0 := by
  rw [h.uniformOn_iff_cancel]
  constructor
  · intro hz u hv p hq i hi
    have hzero : (p.1, 0) ∈ P.monitorBox := by
      refine ⟨hq.1, hq.2.1, hq.2.2.1, fun j ↦ ?_⟩
      rw [map_zero, abs_zero]
      exact (abs_nonneg _).trans (hq.2.2.2 j)
    have hin := hz u hv _ hzero i hi
    simp only [map_zero, add_zero] at hin
    have hd := hz u hv _ hq i hi
    rw [map_add, hin, zero_add] at hd
    exact ⟨hin, hd⟩
  · intro hc u hu p hp i hi
    obtain ⟨hin, hd⟩ := hc u hu p hp i hi
    rw [map_add, hin, hd, zero_add]

/-- A finite list of input directions suffices for all their linear
combinations. No basis assumption or independence of the directions is needed. -/
theorem DriftOn.uniformOn_of_columns [Fintype κ] (h : P.DriftOn)
    (hD : D ⊆ range (command P.dir))
    (hc : ∀ p ∈ P.monitorBox, ∀ i, i + 1 < m → ∀ j,
      fderiv ℝ (P.level i) p.1 (P.inputVec p.1 (P.dir j)) = 0)
    (hd : ∀ p ∈ P.monitorBox, ∀ i, i + 1 < m →
      fderiv ℝ (P.level i) p.1 (injectLast E m p.2) = 0) :
    P.UniformOn D := by
  apply h.uniformOn_iff_separate.mpr
  intro u hu p hp i hi
  refine ⟨?_, hd p hp i hi⟩
  obtain ⟨v, rfl⟩ := hD hu
  have heq : P.inputVec p.1 (command P.dir v) = ∑ j, v j • P.inputVec p.1 (P.dir j) := by
    apply Prod.ext <;> simp [inputVec, command, Prod.fst_sum, Prod.snd_sum]
  simp only [heq, map_sum, map_smul, hc p hp i hi, smul_zero, Finset.sum_const_zero]

/-- Transfer the certificate to the actual closed hold before proving safety. -/
theorem UniformOn.on_hold {u : U} (h : P.UniformOn D) (hm : 0 < m) (hu : u ∈ D)
    (hy : MapsTo y (Icc a b) P.X) (hc : P.center = y a)
    (run : IsJointRunOn F P.A (fun _ ↦ u) x y (Icc a b))
    (he : ContDiffOn ℝ m (stateError x y) (Icc a b))
    (hi : (highObserve (m := m) P.c x y (Icc a b) a P.w P.v P.s).Inside a)
    (first : FirstAfter (highObserve (m := m) P.c x y (Icc a b) a P.w P.v P.s).Hit a b) :
    ∀ t ∈ Icc a b, P.Consistent (jetAt m x y (Icc a b) t) u
      (iteratedDerivWithin m (stateError x y) (Icc a b) t) := by
  have hw := (HighMonitor.bounds_until_first
    (regular_highObserve (fun t ht ↦ (run.model t ht).continuousWithinAt) he
      (uniqueDiffOn_Icc first.1)) hi first).2
  exact fun t ht ↦ h u hu _ (mem_monitorBox hm (hy ht) hc (hw t ht))

end HighData

/-- For fixed levels, the hard set determines the candidates to be certified.
An actual feasible pair supplies the very command used in the hold. -/
theorem HighExact.safe_of_feasible [Finite ι] [Fintype κ] {R : Envelope κ}
    {r ε p : ℝ} (h : HighExact P R r) {box : InputBox U κ} {hb : P.A.inputs = box.inputs}
    {target : E} {hε : 0 < ε} {hp : 0 < p} {z : (κ → ℝ) × ℝ}
    (hm : 1 < m) (hf : (h.program box hb target hε hp).point.Feasible z)
    (hu : P.UniformOn (command P.dir '' (h.program box hb target hε hp).point.hard))
    (hy : MapsTo y (Icc a b) P.X) (hc : P.center = y a)
    (run : IsJointRunOn F P.A (fun _ ↦ command P.dir z.1) x y (Icc a b))
    (he : ContDiffOn ℝ m (stateError x y) (Icc a b))
    (hL : ∀ t ∈ Ico a b, P.highest (jetAt m x y (Icc a b) t) ≠ 0)
    (hs : ∀ i < m, ∀ w < (0 : ℝ), P.α i w ≤ 0) (hz : P.α (m - 1) 0 = 0)
    (hinit : P.Safe (jetAt m x y (Icc a b) a))
    (hi : (highObserve (m := m) P.c x y (Icc a b) a P.w P.v P.s).Inside a)
    (first : FirstAfter (highObserve (m := m) P.c x y (Icc a b) a P.w P.v P.s).Hit a b) :
    ∀ t ∈ Icc a b, 0 ≤ P.b (x t) ∧ P.Safe (jetAt m x y (Icc a b) t) ∧
      0 ≤ P.terminal (jetAt m x y (Icc a b) t) (command P.dir z.1)
        (iteratedDerivWithin m (stateError x y) (Icc a b) t) := by
  have hl := hu.on_hold (by omega) ⟨z.1, hf.1, rfl⟩ hy hc run he hi first
  exact theorem72_on_hold hm h hf.1.2 hy hc run he hl hL hs hz hinit hi first

end SafeAutonomyCBF.EventDriven
