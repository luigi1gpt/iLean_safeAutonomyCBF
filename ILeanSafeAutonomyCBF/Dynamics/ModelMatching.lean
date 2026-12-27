module

public import ILeanSafeAutonomyCBF.Dynamics.InputDegree

set_option linter.style.header false

/-!
# Coordinate data and safety-output matching in Section 7.1

The table of known plant degrees is external data. A separate certificate
checks the chosen model against a specified output. Neither implies a bound
on trajectories or a solution to OCP-U.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.ModelMatching

variable {E U ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Assumption 7.1. A finite coordinate system and a *given* table of degrees
valid for the true field throughout the designated domain. Bijectivity rules
out observing only a proper subset of the coordinates. -/
structure KnownCoordinateDegrees [Zero U] (F : E → U → E)
    (c : ι → E →L[ℝ] ℝ) (D : Set E) (d : ι → ℕ) : Prop where
  finite : Finite ι
  nonempty : Nonempty ι
  basis : Function.Bijective (fun z : E ↦ fun i ↦ c i z)
  degree : ∀ i, HasInputDegreeOn F (c i) D (d i)

variable {F : E → U → E} {c : ι → E →L[ℝ] ℝ} {D B : Set E} {d d' : ι → ℕ}
  {b : E → ℝ} {m : ℕ}

/-- The indexed plant degrees are determined by the field and the coordinates. -/
theorem KnownCoordinateDegrees.unique [Zero U] (h : KnownCoordinateDegrees F c D d)
    (h' : KnownCoordinateDegrees F c D d') : d = d' :=
  funext fun i ↦ (h.degree i).unique (h'.degree i)

variable [NormedAddCommGroup U] [NormedSpace ℝ U]
  {S A : ControlAffineSystem E U}

/-- Coordinate-by-coordinate agreement is an optional check on the model. -/
def CoordinatesMatch (F : E → U → E) (A : ControlAffineSystem E U)
    (c : ι → E →L[ℝ] ℝ) (D B : Set E) (d : ι → ℕ) : Prop :=
  KnownCoordinateDegrees F c D d ∧ ∀ i, A.HasRelativeDegreeOn (c i) B (d i)

/-- Step 1 of Section 7.1 requires the same order for the actual safety
output. The plant and model can evolve in different state domains. -/
def MatchesOutput (F : E → U → E) (A : ControlAffineSystem E U)
    (b : E → ℝ) (D B : Set E) (m : ℕ) : Prop :=
  HasInputDegreeOn F b D m ∧ A.HasRelativeDegreeOn b B m

/-- For a coordinate output, agreement follows by looking up its degree. -/
theorem CoordinatesMatch.output (h : CoordinatesMatch F A c D B d) (i : ι) :
    MatchesOutput F A (c i) D B (d i) :=
  ⟨h.1.degree i, h.2 i⟩

/-- For a known plant order and a smooth model chain, the precise test is
the pattern of vanishing input rows of that output on the model domain. -/
theorem matches_iff_rows (h : HasInputDegreeOn F b D m) (hne : B.Nonempty)
    (hd : ∀ i < m, ∀ z ∈ B, DifferentiableAt ℝ (A.iteratedLieF b i) z) :
    MatchesOutput F A b D B m ↔
      ∀ i < m, ∀ z ∈ B, A.lieG (A.iteratedLieF b i) z ≠ 0 ↔ i + 1 = m := by
  constructor
  · intro k i hi z hz
    exact k.2.input_ne_zero_iff hz hi
  · intro rows
    have hm := h.pos
    refine ⟨h, hne, hm, hd, ?_, ?_⟩
    · intro i hi z hz
      by_contra hn
      exact hi.ne ((rows i (by omega) z hz).mp hn)
    · intro z hz
      exact (rows (m - 1) (by omega) z hz).mpr (by omega)

/-- Equal reference velocities on the ambient space and equal sets of
attainable velocities on the domain preserve every existing output degree.
No identification of the same input value across the two velocity sets is needed. -/
theorem of_velocity_range (h : HasInputDegreeOn F b D m)
    (hzero : ∀ z, F z 0 = A.f z)
    (hvel : ∀ z ∈ D, range (F z) = range (field A z)) :
    MatchesOutput F A b D D m := by
  have h0 (z : E) : F z 0 = field A z 0 := by simp [field, hzero]
  have hc (i : ℕ) : chain (field A) b i = chain F b i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      funext z
      change rate (field A) (chain (field A) b i) z 0 = rate F (chain F b i) z 0
      rw [ih, rate, rate, h0]
  refine ⟨h, hasInputDegreeOn_field_iff.mp ⟨h.nonempty, h.pos, ?_, ?_, ?_⟩⟩
  · intro i hi
    rw [hc]
    exact h.smooth i hi
  · intro i hi z hz u
    have hu : field A z u ∈ range (F z) := by rw [hvel z hz]; exact mem_range_self u
    obtain ⟨v, hv⟩ := hu
    rw [hc, rate, rate, ← hv, ← h0]
    exact h.lower i hi z hz v
  · intro z hz
    obtain ⟨v, hv⟩ := h.leading z hz
    have hu : F z v ∈ range (field A z) := by rw [← hvel z hz]; exact mem_range_self v
    obtain ⟨u, hu⟩ := hu
    refine ⟨u, ?_⟩
    rw [hc, rate, rate, hu, ← h0]
    exact hv

/-- For two affine fields, equal drifts and equal input images suffice.
The gain maps and admissible input sets need not coincide. -/
theorem of_same_drift (h : S.HasRelativeDegreeOn b D m) (hf : S.f = A.f)
    (hg : ∀ z ∈ D, range (S.g z) = range (A.g z)) :
    MatchesOutput (field S) A b D D m := by
  apply of_velocity_range (hasInputDegreeOn_field_iff.mpr h)
  · intro z
    simp [field, hf]
  · intro z hz
    ext v
    constructor
    · rintro ⟨u, rfl⟩
      have hu : S.g z u ∈ range (A.g z) := by rw [← hg z hz]; exact mem_range_self u
      obtain ⟨w, hw⟩ := hu
      exact ⟨w, by rw [field, field, hf, hw]⟩
    · rintro ⟨u, rfl⟩
      have hu : A.g z u ∈ range (S.g z) := by rw [hg z hz]; exact mem_range_self u
      obtain ⟨w, hw⟩ := hu
      exact ⟨w, by rw [field, field, hf, hw]⟩

/-- Equation (7.1) and the physical plant run on one input signal, with
the common admissible set recorded by the model. This is a given pair
of solutions, not an existence assertion. -/
structure IsJointRunOn (F : E → U → E) (A : ControlAffineSystem E U) (u : ℝ → U)
    (x y : ℝ → E) (T : Set ℝ) : Prop where
  admissible : ∀ t ∈ T, u t ∈ A.inputs
  plant : IsSolutionOn (fun p ↦ F p.2 (u p.1)) x T
  model : IsSolutionOn (A.closedLoop (fun p ↦ u p.1)) y T

/-- The same signal appears in both leading derivatives. Matching concerns
order, not equality of the two values or of the two states. -/
theorem MatchesOutput.leading_on {u : ℝ → U} {x y : ℝ → E} {T : Set ℝ} {t : ℝ}
    (h : MatchesOutput F A b D B m) (run : IsJointRunOn F A u x y T)
    (hx : MapsTo x T D) (hy : MapsTo y T B) (hT : UniqueDiffOn ℝ T) (ht : t ∈ T) :
    iteratedDerivWithin m (b ∘ x) T t = rate F (chain F b (m - 1)) (x t) (u t) ∧
    iteratedDerivWithin m (b ∘ y) T t =
      A.iteratedLieF b m (y t) + A.lieG (A.iteratedLieF b (m - 1)) (y t) (u t) :=
  ⟨h.1.iteratedDerivWithin_leading run.plant hx hT ht,
    h.2.iteratedDerivWithin_leading run.model hy hT ht⟩

end SafeAutonomyCBF.ModelMatching
