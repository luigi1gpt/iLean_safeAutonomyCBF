module

public import ILeanSafeAutonomyCBF.Feasibility.Forward
public import ILeanSafeAutonomyCBF.HOCBF.ForwardInvariance
public import ILeanSafeAutonomyCBF.Learning.StateLabels

set_option linter.style.header false

/-!
# State classifiers and feasibility preservation (§5.2.3)

The score in (5.20) is pulled back to the physical state, for example by
composing a common score with several different relative-position maps.
The derivative in (5.21) is that of this composite under the real dynamics.
For moving obstacles include their states in the system. A single control
must satisfy every row at every instant of the solution.
-/

@[expose] public noncomputable section

open Set SafeAutonomyCBF.ControlAffineSystem

namespace SafeAutonomyCBF.Learning

/-- State scores (5.20), orders and extended gains. An index identifies a
constraint instance. Scores of the same type may share a learned function. -/
structure StateClassifier (E J : Type*) where
  H : J → E → ℝ
  order : J → ℕ
  gain : J → ℕ → ℝ → ℝ

namespace StateClassifier

variable {E J : Type*} (C : StateClassifier E J)

/-- Joint acceptance includes the zero level. -/
def accepted : Set E := {z | ∀ j, 0 ≤ C.H j z}

/-- No false positives for a specified *joint* feasibility target. -/
def Sound (D : Set E) : Prop := C.accepted ⊆ D

/-- Perfect classification in both directions on the whole state space. -/
def Exact (D : Set E) : Prop := C.accepted = D

/-- Exact classification needs coverage as well as soundness. -/
theorem exact_iff (D : Set E) : C.Exact D ↔ C.Sound D ∧ D ⊆ C.accepted :=
  Set.Subset.antisymm_iff

/-- Individual exact classifiers identify the intersection. Transfer to a
joint problem additionally needs the intersection to imply joint feasibility. -/
theorem sound_iff_of_individual {A : J → Set E} {D : Set E}
    (h : ∀ j z, 0 ≤ C.H j z ↔ z ∈ A j) :
    C.Sound D ↔ (⋂ j, A j) ⊆ D := by
  have he : C.accepted = ⋂ j, A j := by
    ext z
    simp only [accepted, mem_ofPred_eq, mem_iInter, h]
  rw [Sound, he]

/-- The labels for the isolated QPs are exact on all states. A common
feasibility target still needs a separate transfer implication. -/
theorem sound_iff_of_labels {P V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (O : Online P E V J) (θ : P)
    (n : J → ℕ) (D : Set E)
    (h : ∀ j, FitsStates id (C.H j) ((O.isolated j).HasQPPath θ (n j)) univ) :
    C.Sound D ↔ ∀ z, (∀ j, (O.isolated j).HasQPPath θ (n j) z) → z ∈ D := by
  have he (j : J) (z : E) : 0 ≤ C.H j z ↔ (O.isolated j).HasQPPath θ (n j) z :=
    h j z (mem_univ _)
  simp only [Sound, Set.subset_def, accepted, mem_ofPred_eq, he]

variable {U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] (S : ControlAffineSystem E U)

/-- All initial levels in the corrected application of Theorem 3.2.
A zero order cannot silently pass an empty level test. -/
def core : Set E :=
  {z | ∀ j, 0 < C.order j ∧ ∀ i < C.order j,
    0 ≤ S.autonomousPsi (C.H j) (C.gain j) i z}

/-- The state-only Lie expansion (5.21), including the sum of differentiated
gain terms, with the admissible input constraint. -/
def inputs (j : J) (z : E) : Set U :=
  {u ∈ S.inputs | 0 ≤ S.autonomousValue (C.H j) (C.gain j) (C.order j) z u}

/-- An actual common input, even for an empty family of learned constraints. -/
def jointInputs (z : E) : Set U := {u ∈ S.inputs | ∀ j, u ∈ C.inputs S j z}

/-- Checking every initial level implies the score tests of (5.20). -/
theorem core_subset : C.core S ⊆ C.accepted :=
  fun _ hz j ↦ (hz j).2 0 (hz j).1

/-- At order one, the score tests are exactly the initial-level tests. -/
theorem core_eq_of_order_one (hm : ∀ j, C.order j = 1) : C.core S = C.accepted := by
  refine Subset.antisymm (C.core_subset S) ?_
  intro z hz j
  rw [hm j]
  refine ⟨Nat.zero_lt_one, ?_⟩
  intro i hi
  obtain rfl : i = 0 := by omega
  exact hz j

/-- Equation (5.21) agrees with the autonomous specialization of (3.7). -/
theorem inputs_eq_bookInputs (j : J) (hm : 0 < C.order j) (t : ℝ) (z : E) :
    C.inputs S j z = S.bookInputs (C.H j ∘ Prod.snd) (C.gain j) (C.order j) (t, z) := by
  ext u
  rw [mem_bookInputs_iff, bookValue_autonomous _ _ _ hm]
  rfl

/-- Sufficient differentiability and sign hypotheses. No optimization or
classifier accuracy is hidden in this certificate. The sign condition is
implied by strictly increasing gains on the real line vanishing at zero. -/
structure Regular : Prop where
  chain : ∀ j, S.HasHOCBFChain (C.H j ∘ Prod.snd) (C.gain j) (C.order j) 0
  terms : ∀ j i l, i + l + 1 < C.order j →
    Differentiable ℝ (S.iteratedLieF (C.gain j i ∘ S.autonomousPsi (C.H j) (C.gain j) i) l)
  sign : ∀ j i, i < C.order j → ∀ r < (0 : ℝ), C.gain j i r ≤ 0

variable {C S} {D : Set E} {k : ℝ × E → U} {x : ℝ → E} {a d t : ℝ}

/-- The input set in (5.21) is exactly the recursive last-row input set. -/
theorem Regular.inputs_eq_hocbfInputs (h : C.Regular S) (j : J) (ht : 0 ≤ t) (z : E) :
    C.inputs S j z = S.hocbfInputs (C.H j ∘ Prod.snd) (C.gain j) (C.order j) (t, z) := by
  have hj := h.chain j
  have hdeg := hasTimeRelativeDegreeOn_autonomous_iff.mp hj.degree
  have hlast := hj.last t ht z
  rw [iteratedTotalF_autonomous] at hlast
  rw [C.inputs_eq_bookInputs S j hj.degree.pos t]
  apply bookInputs_eq_hocbfInputs_of_eq
  intro u _
  symm
  exact hocbfValue_autonomous_eq_bookValue
    (fun l hl y ↦ hdeg.smooth l hl y ⟨(0, y), ⟨le_rfl, mem_univ _⟩, rfl⟩)
    (h.terms j) hlast hj.degree.pos u

/-- Theorem 5.1, first step. The actual trajectory keeps *all* initial
levels on any closed interval where the common control satisfies (5.21). -/
theorem Regular.core_on (h : C.Regular S) (ha : 0 ≤ a)
    (hx : IsSolutionOn (S.closedLoop k) x (Icc a d)) (h0 : x a ∈ C.core S)
    (hu : ∀ s ∈ Icc a d, k (s, x s) ∈ C.jointInputs S (x s)) :
    ∀ s ∈ Icc a d, x s ∈ C.core S := by
  intro s hs j
  have hj := h.chain j
  have start : x a ∈ S.hocbfRegion (C.H j ∘ Prod.snd) (C.gain j) (C.order j) a := by
    apply mem_hocbfRegion_iff.mpr
    intro i hi
    rw [hocbfPsi_autonomous]
    exact (h0 j).2 i hi
  have hm := hj.mem_on ha hx start (fun i hi _ _ ↦ h.sign j i hi _) (by
    intro v hv _
    have hvu := (hu v hv).2 j
    rw [h.inputs_eq_hocbfInputs j (ha.trans hv.1)] at hvu
    exact hvu.2) s hs
  refine ⟨hj.degree.pos, fun i hi ↦ ?_⟩
  have hi' := mem_hocbfRegion_iff.mp hm i hi
  rw [hocbfPsi_autonomous] at hi'
  exact hi'

/-- An inner approximation suffices for starts in its certified core.
No statement is made for arbitrary feasible starts outside that core. -/
theorem Regular.feasible_along (h : C.Regular S) (hs : C.Sound D)
    (hx : IsSolution (S.closedLoop k) x) (h0 : x 0 ∈ C.core S)
    (hu : ∀ s ≥ 0, k (s, x s) ∈ C.jointInputs S (x s)) :
    ∀ s ≥ 0, x s ∈ D := by
  intro s hs'
  exact hs (C.core_subset S (h.core_on le_rfl
    (IsSolutionOn.mono (T := Ici 0) hx Icc_subset_Ici_self) h0
    (fun v hv ↦ hu v hv.1) s (right_mem_Icc.mpr hs')))

/-- Definition 5.2 for every feasible start. It is enough to certify the
entire high-order core inside D and cover D by that core. No claim of
existence follows merely from quantifying over solutions. -/
theorem Regular.forwardInvariant (h : C.Regular S)
    (hs : C.core S ⊆ D) (hcover : D ⊆ C.core S)
    (hu : ∀ y, IsSolution (S.closedLoop k) y → y 0 ∈ D →
      ∀ s ≥ 0, k (s, y s) ∈ C.jointInputs S (y s)) :
    IsFeasibilityForwardInvariant (S.closedLoop k) D := by
  intro y hy h0 s ht
  exact hs (h.core_on le_rfl (IsSolutionOn.mono (T := Ici 0) hy Icc_subset_Ici_self)
    (hcover h0) (fun v hv ↦ hu y hy h0 v hv.1) s (right_mem_Icc.mpr ht))

/-- Exact zero-level classification identifies the entire core when every
feasible start also passes the higher initial tests. -/
theorem Regular.core_eq_of_exact (h : C.Regular S) (he : C.Exact D)
    (hinit : ∀ z ∈ D, ∀ j i, 0 < i → i < C.order j →
      0 ≤ S.autonomousPsi (C.H j) (C.gain j) i z) :
    C.core S = D := by
  obtain ⟨hs, hc⟩ := (C.exact_iff D).mp he
  refine Subset.antisymm ((C.core_subset S).trans hs) ?_
  intro z hz j
  refine ⟨(h.chain j).degree.pos, ?_⟩
  intro i hi
  cases i with
  | zero => exact (hc hz) j
  | succ i => exact hinit z hz j _ (Nat.succ_pos i) hi

/-- Corrected Theorem 5.1 under exact joint classification. The extra
initial tests apply to *every* feasible start, not just one observed state. -/
theorem Regular.forwardInvariant_of_exact (h : C.Regular S) (he : C.Exact D)
    (hinit : ∀ z ∈ D, ∀ j i, 0 < i → i < C.order j →
      0 ≤ S.autonomousPsi (C.H j) (C.gain j) i z)
    (hu : ∀ y, IsSolution (S.closedLoop k) y → y 0 ∈ D →
      ∀ s ≥ 0, k (s, y s) ∈ C.jointInputs S (y s)) :
    IsFeasibilityForwardInvariant (S.closedLoop k) D := by
  have eq := h.core_eq_of_exact he hinit
  exact h.forwardInvariant eq.subset eq.ge hu

/-- The original zero-level initialization suffices at relative degree one. -/
theorem Regular.forwardInvariant_one (h : C.Regular S) (he : C.Exact D)
    (hm : ∀ j, C.order j = 1)
    (hu : ∀ y, IsSolution (S.closedLoop k) y → y 0 ∈ D →
      ∀ s ≥ 0, k (s, y s) ∈ C.jointInputs S (y s)) :
    IsFeasibilityForwardInvariant (S.closedLoop k) D := by
  apply h.forwardInvariant_of_exact he _ hu
  intro z _ j i hi hlt
  rw [hm j] at hlt
  omega

/-- Corrected Theorem 5.1 for the original fixed-horizon OCP. The plant,
physical solution and feasibility query refer to the very same system. -/
theorem Regular.ocp_restarts {ι : Type*} {P : OCP E U ι} (h : C.Regular P.sys)
    (hs : C.Sound P.feasibleStarts) (hx : IsSolution (P.sys.closedLoop k) x)
    (h0 : x 0 ∈ C.core P.sys)
    (hu : ∀ s ≥ 0, k (s, x s) ∈ C.jointInputs P.sys (x s)) :
    ∀ s ≥ 0, ∃ y u, ({ P with initial := x s } : OCP E U ι).Feasible y u :=
  h.feasible_along hs hx h0 hu

end StateClassifier

end SafeAutonomyCBF.Learning
