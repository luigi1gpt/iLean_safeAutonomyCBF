module

public import ILeanSafeAutonomyCBF.EventDriven.Program
public import ILeanSafeAutonomyCBF.EventDriven.Safety

set_option linter.style.header false

/-!
# One decision of Algorithm 1 with a post-switch velocity budget

At a synchronized state `Q.y`, the unknown plant supplies a mathematical
reference test. An implementable filter may instead use any certified
upper bound `G` on the original hard set. A fixed positive reserve keeps
the inequalities closed without accepting contact at the new start.
An arbitrary bound need not give a quadratic program.
-/

@[expose] public noncomputable section

open Set SafeAutonomyCBF.ModelMatching

namespace SafeAutonomyCBF.EventDriven.Program

variable {E U ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] (Q : Program E U κ)

/-- Magnitudes at the synchronized point under the *new* input. -/
def actualRate (C : Cell E ι) (F : E → U → E) (v : U) (i : ι) : ℝ :=
  |C.c i (errorRate F Q.model Q.y Q.y v)|

variable [Fintype κ]

/-- A bound needs to hold only on commands surviving the original hard rows. -/
def Certifies (C : Cell E ι) (F : E → U → E) (G : U → ι → ℝ) : Prop :=
  ∀ u ∈ Q.point.hard, ∀ i, Q.actualRate C F (command Q.dir u) i ≤ G (command Q.dir u) i

/-- Strict velocity restart with a single admissible robust command. -/
def CanRestart (C : Cell E ι) (F : E → U → E) : Prop :=
  ∃ u ∈ Q.point.hard, ∀ i, Q.actualRate C F (command Q.dir u) i < C.v i

/-- The same objective and freely relaxed CLF, with additional hard inequalities. -/
def guarded (C : Cell E ι) (G : U → ι → ℝ) (η : ℝ) : PointProblem (κ → ℝ) :=
  { Q.point with hard := {u | u ∈ Q.point.hard ∧ ∀ i, G (command Q.dir u) i + η ≤ C.v i} }

variable {C : Cell E ι} {G : U → ι → ℝ} {η : ℝ} {F : E → U → E} {z : (κ → ℝ) × ℝ}

/-- The CLF slack cannot pay for a missing velocity reserve. -/
theorem guarded_feasible_iff :
    (Q.guarded C G η).Feasible z ↔ Q.point.Feasible z ∧
      ∀ i, G (command Q.dir z.1) i + η ≤ C.v i :=
  ⟨fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

/-- Exact nonemptiness test with the same command in all three constraints. -/
theorem guarded_isFeasible_iff :
    (Q.guarded C G η).IsFeasible ↔ ∃ u, command Q.dir u ∈ Q.model.inputs ∧
      0 ≤ Q.R.row u ∧ ∀ i, G (command Q.dir u) i + η ≤ C.v i := by
  rw [Q.inputs_eq, PointProblem.isFeasible_iff]
  exact exists_congr fun _ ↦ and_assoc

/-- Reuse an old optimum only if that particular decision passes the new test. -/
theorem guarded_optimal_of_optimal (hz : Q.point.IsOptimal z)
    (hb : ∀ i, G (command Q.dir z.1) i + η ≤ C.v i) :
    (Q.guarded C G η).IsOptimal z :=
  ⟨Q.guarded_feasible_iff.mpr ⟨hz.1, hb⟩, fun w hw ↦
    hz.2 w (Q.guarded_feasible_iff.mp hw).1⟩

/-- Compactness is needed only for the input coordinates. Closed guard
inequalities and a continuous envelope allow the slack to be eliminated. -/
theorem guarded_hasOptimum_iff (hc : IsCompact {u | command Q.dir u ∈ Q.box.inputs})
    (hg : ∀ i, Continuous (fun v ↦ G v i)) :
    (Q.guarded C G η).HasOptimum ↔ (Q.guarded C G η).IsFeasible := by
  refine ⟨fun ⟨w, h⟩ ↦ ⟨w, h.1⟩, fun hf ↦ ?_⟩
  have hu : Continuous (command Q.dir) :=
    continuous_finsetSum _ fun i _ ↦ (continuous_apply i).smul continuous_const
  have hr : Continuous Q.R.row := by
    unfold Envelope.row Robust.robustRow
    apply continuous_const.add
    refine continuous_finsetSum _ fun i _ ↦ ?_
    simp only [Robust.signedTerm_eq_min (Q.ordered i)]
    exact (continuous_const.mul (continuous_apply i)).min
      (continuous_const.mul (continuous_apply i))
  have hclosed : IsClosed {u | ∀ i, G (command Q.dir u) i + η ≤ C.v i} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_le
      (((hg i).comp hu).add continuous_const) continuous_const
  apply (Q.guarded C G η).hasOptimum_of_compact hf
  · exact (hc.inter_right (isClosed_le continuous_const hr)).inter_right hclosed
  · exact (hu.norm.pow 2).continuousOn
  · let V : E → ℝ := fun y ↦ ‖y - Q.target‖ ^ 2
    exact ((continuous_const.add ((Q.model.lieG V Q.y).continuous.comp hu)).add
      continuous_const).continuousOn

/-- A finite monitor family has a common positive reserve at every strict
witness. The empty family imposes no additional restriction. -/
theorem canRestart_iff [Finite ι] :
    Q.CanRestart C F ↔ ∃ η > 0, (Q.guarded C (Q.actualRate C F) η).IsFeasible := by
  constructor
  · rintro ⟨u, hu, h⟩
    let r := fun i ↦ C.v i - Q.actualRate C F (command Q.dir u) i
    have margin : ∃ η > 0, ∀ i, η ≤ r i := by
      cases isEmpty_or_nonempty ι with
      | inl hι => exact ⟨1, one_pos, fun i ↦ (hι.false i).elim⟩
      | inr hι =>
        let _ : Fintype ι := Fintype.ofFinite ι
        obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
        exact ⟨r j, sub_pos.mpr (h j), fun i ↦ hj i (Finset.mem_univ i)⟩
    obtain ⟨η, hη, hbound⟩ := margin
    refine ⟨η, hη, (Q.guarded C _ η).isFeasible_iff.mpr ⟨u, hu, fun i ↦ ?_⟩⟩
    exact (le_sub_iff_add_le'.mp (hbound i))
  · rintro ⟨η, hη, hf⟩
    obtain ⟨u, hu, h⟩ := (Q.guarded C _ η).isFeasible_iff.mp hf
    exact ⟨u, hu, fun i ↦ lt_of_lt_of_le (lt_add_of_pos_right _ hη) (h i)⟩

/-- The optimum here belongs to a closed inner problem, not necessarily
to the open strict-restart problem. -/
theorem canRestart_iff_hasOptimum [Finite ι]
    (hc : IsCompact {u | command Q.dir u ∈ Q.box.inputs})
    (hg : ∀ i, Continuous (fun v ↦ Q.actualRate C F v i)) :
    Q.CanRestart C F ↔ ∃ η > 0, (Q.guarded C (Q.actualRate C F) η).HasOptimum := by
  rw [Q.canRestart_iff]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ (Q.guarded_hasOptimum_iff hc hg).symm

/-- Certify a computable majorant using the old reading, drift correction
and an upper bound on switch mismatch, including any change of gain. -/
theorem certifies_of_reset {A : ControlAffineSystem E U} {y Δ : E}
    (hr : IsModelReset A Q.model Q.y y Q.y Δ) (old : U)
    (hb : ∀ u ∈ Q.point.hard, ∀ i, |C.c i (F Q.y old - field A y old - Δ)| +
      |C.c i (resetMismatch F A Q.model Q.y y old (command Q.dir u))| ≤ G (command Q.dir u) i) :
    Q.Certifies C F G := by
  intro u hu i
  rw [actualRate, errorRate, hr.residual F old, map_add]
  exact (abs_add_le _ _).trans (hb u hu i)

/-- A certified closed filter is sound for any feasible pair it returns. -/
theorem guarded_canRestart (hcert : Q.Certifies C F G) (hη : 0 < η)
    (hf : (Q.guarded C G η).IsFeasible) : Q.CanRestart C F := by
  obtain ⟨u, hu, hg⟩ := (Q.guarded C G η).isFeasible_iff.mp hf
  exact ⟨u, hu, fun i ↦ (hcert u hu i).trans_lt
    (lt_of_lt_of_le (lt_add_of_pos_right _ hη) (hg i))⟩

variable {A : ControlAffineSystem E U} {x y : ℝ → E} {old Δ : E} {a b : ℝ}

/-- Establish strict membership using the command actually returned,
without assuming that every admissible command can restart. -/
theorem guarded_inside (hcert : Q.Certifies C F G) (hη : 0 < η)
    (hz : (Q.guarded C G η).Feasible z)
    (hr : IsModelReset A Q.model (x a) old (y a) Δ) (hy₀ : Q.y = y a)
    (hw : ∀ i, 0 < C.w i) (hs : ∀ i, 0 < C.s i) :
    (observe C.c F Q.model x y (command Q.dir z.1) a C.w C.v C.s).Inside a := by
  apply (inside_reset_iff hr hw hs).mpr
  intro i
  rw [hr.state, ← show Q.y = x a from hy₀.trans hr.state]
  exact (hcert z.1 hz.1.1 i).trans_lt
    (lt_of_lt_of_le (lt_add_of_pos_right _ hη) (hz.1.2 i))

/-- Conditional Theorem 7.1 through first contact after a guarded decision.
The joint solution, its regularity and the first contact are still required. -/
theorem guarded_safe_on_hold [Finite ι] {α : ℝ → ℝ} {D B : Set E}
    (hcert : Q.Certifies C F G) (hη : 0 < η) (hz : (Q.guarded C G η).Feasible z)
    (hr : IsModelReset A Q.model (x a) old (y a) Δ) (hy₀ : Q.y = y a)
    (hw : ∀ i, 0 < C.w i) (hs : ∀ i, 0 < C.s i)
    (he : Exact C Q.model α Q.dir Q.R) (hα : α 0 = 0) (hc : C.center = y a)
    (hdeg : MatchesOutput F Q.model C.b D B 1)
    (hx : MapsTo x (Icc a b) D) (hy : MapsTo y (Icc a b) C.X) (ha : 0 ≤ C.b (x a))
    (run : IsJointRunOn F Q.model (fun _ ↦ command Q.dir z.1) x y (Icc a b))
    (hv : ContinuousOn (fun t ↦ F (x t) (command Q.dir z.1)) (Icc a b))
    (first : FirstAfter (observe C.c F Q.model x y (command Q.dir z.1) a C.w C.v C.s).Hit a b) :
    ∀ t ∈ Icc a b, 0 ≤ C.b (x t) ∧
      0 ≤ rate F C.b (x t) (command Q.dir z.1) + α (C.b (x t)) :=
  theorem71_on_hold he hz.1.1.2 hα hc hdeg hx hy ha run hv
    (Q.guarded_inside hcert hη hz hr hy₀ hw hs) first

end SafeAutonomyCBF.EventDriven.Program
