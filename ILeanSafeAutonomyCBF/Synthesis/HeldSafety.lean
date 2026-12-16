module

public import ILeanSafeAutonomyCBF.HOCBF.AlongSolution
public import ILeanSafeAutonomyCBF.HOCBF.IntegralSafety
public import ILeanSafeAutonomyCBF.SampledData.IntervalSafety

set_option linter.style.header false

/-!
# Intersample safety of high order controllers (§3.5)

Each closed piece uses its own decision, including for its one-sided derivative
at the right endpoint. Only the state is joined. The input switches on half-open
intervals. After augmentation the new decision is held, while the integrated
part of the original input continues to evolve.
-/

@[expose] public noncomputable section

open Set
open scoped NNReal

namespace SafeAutonomyCBF.SampledData

/-- Reserve at the update and an independent loss estimate along the actual
held trajectory. Each hard row can use a different rate on each interval. -/
def HasHoldMargin (a d : ℝ) (row : ℝ → ℝ) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ L * (d - a) ≤ row a ∧
    ∀ t ∈ Icc a d, row a - L * (t - a) ≤ row t

variable {a d t : ℝ} {row : ℝ → ℝ}

/-- A Lipschitz estimate on the time trace of a row suffices to bound its loss.
This includes both explicit time dependence and state motion. -/
theorem HasHoldMargin.of_lipschitz {L : ℝ≥0} (hlip : LipschitzOnWith L row (Icc a d))
    (hmargin : L * (d - a) ≤ row a) : HasHoldMargin a d row := by
  refine ⟨L, L.property, hmargin, ?_⟩
  intro s hs
  have h := hlip.le_add_mul (left_mem_Icc.mpr (hs.1.trans hs.2)) hs
  rw [dist_comm a s, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)] at h
  exact sub_le_iff_le_add.mpr h

/-- The reserve covers the entire closed interval, including its last instant. -/
theorem HasHoldMargin.nonneg (h : HasHoldMargin a d row) (ht : t ∈ Icc a d) : 0 ≤ row t := by
  obtain ⟨L, hL, hm, hd⟩ := h
  have hle := (mul_le_mul_of_nonneg_left (sub_le_sub ht.2 (le_refl a)) hL).trans hm
  exact (sub_nonneg.mpr hle).trans (hd t ht)

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {τ : Schedule} {x : ℕ → ℝ → E} {I : Set ℝ}

/-- Splice certificates for a time-dependent intersection without restarting
its clock at the switches or requiring a derivative across a switch. -/
theorem IsExecution.safe_of_time_step {F : ℕ → ℝ × E → E} {C : ℝ → Set E}
    (hx : IsExecution τ F x) (hcov : τ.Covers I) (h₀ : x 0 (τ.tick 0) ∈ C (τ.tick 0))
    (hs : ∀ n, x n (τ.tick n) ∈ C (τ.tick n) →
      ∀ t ∈ Icc (τ.tick n) (τ.tick (n + 1)), x n t ∈ C t) :
    ∀ t ∈ I, τ.stitch x t ∈ C t := by
  have hleft (n : ℕ) : x n (τ.tick n) ∈ C (τ.tick n) := by
    induction n with
    | zero => exact h₀
    | succ n ih =>
      rw [← hx.join n]
      exact hs n ih _ ⟨(τ.strict n.lt_succ_self).le, le_rfl⟩
  intro s ht
  obtain ⟨i, hi⟩ := hcov s ht
  rw [hx.stitch_eq hi]
  exact hs i (hleft i) s hi

variable [NormedAddCommGroup U] [NormedSpace ℝ U]
  {S : ControlAffineSystem E U} {b : ℝ × E → ℝ} {α : ℕ → ℝ → ℝ} {m : ℕ} {u : ℕ → U}

/-- Local comparison rule for the main chain. This also admits the quadratic
comparison lemma when a gain fails the sign test at negative arguments. -/
def PreservesHOCBF (τ : Schedule) (S : ControlAffineSystem E U)
    (b : ℝ × E → ℝ) (α : ℕ → ℝ → ℝ) (m : ℕ) (u : ℕ → U) (x : ℕ → ℝ → E) : Prop :=
  ∀ n, x n (τ.tick n) ∈ S.hocbfRegion b α m (τ.tick n) →
    (∀ t ∈ Icc (τ.tick n) (τ.tick (n + 1)), u n ∈ S.hocbfInputs b α m (t, x n t)) →
    ∀ t ∈ Icc (τ.tick n) (τ.tick (n + 1)), x n t ∈ S.hocbfRegion b α m t

/-- A trajectory-local rule. It does not require a nonzero final coefficient
at every state or infer feasibility when that coefficient vanishes. -/
theorem PreservesHOCBF.of_sign (hx : IsHeldExecution τ S u x)
    (hreg : ∀ n, ∀ i < m, ∀ t ∈ Icc (τ.tick n) (τ.tick (n + 1)),
      DifferentiableAt ℝ (S.hocbfPsi b α i) (t, x n t))
    (hlow : ∀ n i, i + 1 < m → ∀ t ∈ Icc (τ.tick n) (τ.tick (n + 1)),
      S.timeLieG (S.hocbfPsi b α i) (t, x n t) = 0)
    (hsign : ∀ i < m, ∀ r < (0 : ℝ), α i r ≤ 0) : PreservesHOCBF τ S b α m u x :=
  fun n hn ↦ ControlAffineSystem.hocbf_mem_on_of_sign (hx.execution.solution n)
    hn (hreg n) (hlow n) hsign

/-- Reuse a chain certified from the initial time on all subsequent pieces. -/
theorem PreservesHOCBF.of_chain (hx : IsHeldExecution τ S u x)
    (h : S.HasHOCBFChain b α m (τ.tick 0))
    (hs : ∀ i < m, ∀ r < (0 : ℝ), α i r ≤ 0) : PreservesHOCBF τ S b α m u x :=
  fun n hn hu ↦ h.mem_on (τ.strict.monotone (Nat.zero_le n)) (hx.execution.solution n)
    hn (fun i hi _ _ ↦ hs i hi _) (fun s hst _ ↦ (hu s hst).2)

namespace IsHeldExecution

/-- HOCBF safety from the selected hard row on each piece. At a shared
endpoint both certificates use the same state but can use different inputs. -/
theorem safe_of_hocbf (hx : IsHeldExecution τ S u x) (hcov : τ.Covers I)
    (h₀ : x 0 (τ.tick 0) ∈ S.hocbfRegion b α m (τ.tick 0))
    (hstep : PreservesHOCBF τ S b α m u x)
    (hrows : ∀ n, ∀ t ∈ Icc (τ.tick n) (τ.tick (n + 1)),
      u n ∈ S.hocbfInputs b α m (t, x n t)) :
    ∀ t ∈ I, τ.stitch x t ∈ S.hocbfRegion b α m t :=
  hx.execution.safe_of_time_step hcov h₀ fun n hn ↦ hstep n hn (hrows n)

/-- A strengthened update inequality and a bound on actual row loss suffice
in place of enforcing the last inequality at every interior time. -/
theorem safe_of_hocbf_margin (hx : IsHeldExecution τ S u x) (hcov : τ.Covers I)
    (h₀ : x 0 (τ.tick 0) ∈ S.hocbfRegion b α m (τ.tick 0))
    (hstep : PreservesHOCBF τ S b α m u x)
    {L : ℕ → ℝ} (hL : ∀ n, 0 ≤ L n)
    (hmargin : ∀ n, L n * (τ.tick (n + 1) - τ.tick n) ≤
      S.hocbfValue b α m (τ.tick n, x n (τ.tick n)) (u n))
    (hdrop : ∀ n, ∀ t ∈ Icc (τ.tick n) (τ.tick (n + 1)),
      S.hocbfValue b α m (τ.tick n, x n (τ.tick n)) (u n) - L n * (t - τ.tick n) ≤
        S.hocbfValue b α m (t, x n t) (u n)) :
    ∀ t ∈ I, τ.stitch x t ∈ S.hocbfRegion b α m t := by
  refine hx.safe_of_hocbf hcov h₀ hstep ?_
  intro n s hs
  have hm : HasHoldMargin (τ.tick n) (τ.tick (n + 1))
      (fun r ↦ S.hocbfValue b α m (r, x n r) (u n)) := ⟨L n, hL n, hmargin n, hdrop n⟩
  exact ⟨hx.inputs n, hm.nonneg hs⟩

variable {Z N V ι : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup N] [NormedSpace ℝ N]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {W : IntegralExtension S Z N V ι}
  {g : E → ℝ} {v : ℕ → N × V} {y : ℕ → ℝ → E × Z}

/-- For an augmented decision held on a half-open interval, the plant sees
the current auxiliary state, not its value at the last sample. -/
theorem solution_hold_project (hx : IsHeldExecution τ W.system v y) (n : ℕ) :
    IsSolutionOn (S.closedLoop (fun p ↦ W.R (τ.hold v p.1).1 + W.J (τ.stitch y p.1).2))
      (fun t ↦ (τ.stitch y t).1) (Ico (τ.tick n) (τ.tick (n + 1))) ∧
    IsSolutionOn (W.aux.closedLoop (fun p ↦ (τ.hold v p.1).2))
      (fun t ↦ (τ.stitch y t).2) (Ico (τ.tick n) (τ.tick (n + 1))) :=
  ControlAffineSystem.solutionOn_augment_iff.mp (hx.solution_hold n)

/-- Propagate the full main intersection together with every lower and upper
auxiliary chain, using the same augmented decision in all rows. -/
theorem safe_of_ihocbf (hx : IsHeldExecution τ W.system v y) (hcov : τ.Covers I)
    (h₀ : y 0 (τ.tick 0) ∈ W.jointRegion g α m (τ.tick 0))
    (hstep : PreservesHOCBF τ W.system (integralOutput g) α m v y)
    (hb : W.bounds.HasChains W.aux (τ.tick 0)) (hs : W.bounds.SignCondition)
    (hrows : ∀ n, ∀ t ∈ Icc (τ.tick n) (τ.tick (n + 1)), v n ∈ W.inputs g α m (t, y n t)) :
    ∀ t ∈ I, τ.stitch y t ∈ W.jointRegion g α m t := by
  refine hx.execution.safe_of_time_step hcov h₀ ?_
  intro n hn s hst
  refine ⟨hstep n hn.1 (fun r hr ↦ IntegralExtension.inputs_subset (hrows n r hr)) s hst, ?_⟩
  intro j side
  have hz := ControlAffineSystem.solutionOn_augment_snd (S := S) (A := W.aux)
    (R := W.R) (J := W.J) (hUn := W.closed) (hx.execution.solution n)
  exact (hb j side).mem_on (τ.strict.monotone (Nat.zero_le n)) hz (hn.2 j side)
    (fun i hi _ _ ↦ hs j side i hi _) (fun r hr _ ↦ (hrows n r hr).1.2.2 j side) s hst

/-- Separate loss bounds and reserves are required for the main row and
for both sides of every auxiliary bound in this sufficient test. -/
theorem safe_of_ihocbf_margin (hx : IsHeldExecution τ W.system v y) (hcov : τ.Covers I)
    (h₀ : y 0 (τ.tick 0) ∈ W.jointRegion g α m (τ.tick 0))
    (hstep : PreservesHOCBF τ W.system (integralOutput g) α m v y)
    (hb : W.bounds.HasChains W.aux (τ.tick 0)) (hs : W.bounds.SignCondition)
    (hmain : ∀ n, HasHoldMargin (τ.tick n) (τ.tick (n + 1))
      (fun s ↦ W.system.hocbfValue (integralOutput g) α m (s, y n s) (v n)))
    (haux : ∀ n j side, HasHoldMargin (τ.tick n) (τ.tick (n + 1))
      (fun s ↦ W.aux.hocbfValue (W.bounds.margin j side) (W.bounds.gain j side)
        (W.bounds.order j) (s, (y n s).2) (v n).2)) :
    ∀ t ∈ I, τ.stitch y t ∈ W.jointRegion g α m t :=
  hx.safe_of_ihocbf hcov h₀ hstep hb hs fun n _ ht ↦
    ⟨⟨(hx.inputs n).1, (hx.inputs n).2, fun j side ↦ (haux n j side).nonneg ht⟩,
      (hmain n).nonneg ht⟩

/-- Joint safety at positive orders implies output safety and admissibility
of the original control, including the new direct decision at a switch. -/
theorem project_safe (hx : IsHeldExecution τ W.system v y) (hm : 0 < m)
    (hp : ∀ j, 0 < W.bounds.order j)
    (hjoint : ∀ t ∈ I, τ.stitch y t ∈ W.jointRegion g α m t) :
    ∀ t ∈ I, (τ.stitch y t).1 ∈ safeSet g ∧
      W.R (τ.hold v t).1 + W.J (τ.stitch y t).2 ∈ S.inputs := by
  intro s hs
  have h := hjoint s hs
  exact ⟨h.1 0 hm, W.admissible _ (hx.inputs (τ.index s)).1 _
    (AuxiliaryBounds.region_subset_box hp h.2)⟩

end IsHeldExecution

end SafeAutonomyCBF.SampledData
