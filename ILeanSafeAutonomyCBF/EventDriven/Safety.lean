module

public import ILeanSafeAutonomyCBF.EventDriven.RobustRow
import Mathlib.Analysis.Calculus.Deriv.Comp

set_option linter.style.header false

/-!
# Theorem 7.1 on one held interval

Neither the event bounds nor Assumption 7.1 imply membership in the safe set.
At a zero of the output the search domain contains the actual state. The
strict interior velocity margin then supplies a positive output derivative.
Only after proving invariance do we apply the ordinary bound on the whole hold.
-/

@[expose] public noncomputable section

open Set SafeAutonomyCBF.ModelMatching

namespace SafeAutonomyCBF.EventDriven

variable {E U ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [Finite ι] [Fintype κ]
  {C : Cell E ι} {A : ControlAffineSystem E U} {F : E → U → E} {α : ℝ → ℝ}
  {dir : κ → U} {R : Envelope κ} {j a b : ℝ} {u : κ → ℝ} {x y : ℝ → E} {D B : Set E}

omit [NormedSpace ℝ U] [Finite ι] in
/-- A first-order plant output has a nonzero differential on its degree domain. -/
theorem differential_ne_zero {z : E} {g : E → ℝ} (hd : HasInputDegreeOn F g D 1) (hz : z ∈ D) :
    fderiv ℝ g z ≠ 0 := by
  obtain ⟨v, hv⟩ := hd.leading z hz
  intro h
  exact hv (by simp [chain, rate, h])

/-- A certified row suffices on a closed hold. Only the velocity error
needs strict bounds before the endpoint. This applies to a truncated hold
as well as to a completed event interval. -/
theorem Bound.on_hold (h : Bound C A α dir R j)
    (hr : 0 ≤ Robust.robustRow j R.lo R.hi u) (hα : α 0 = 0) (hc : C.center = y a)
    (hd : HasInputDegreeOn F C.b D 1) (hx : MapsTo x (Icc a b) D) (hy : MapsTo y (Icc a b) C.X)
    (ha : 0 ≤ C.b (x a)) (run : IsJointRunOn F A (fun _ ↦ command dir u) x y (Icc a b))
    (hw : ∀ t ∈ Icc a b, (observe C.c F A x y (command dir u) a C.w C.v C.s).Within t)
    (hv : ∀ t ∈ Ico a b, ∀ i,
      |C.c i (errorRate F A (x t) (y t) (command dir u))| < C.v i) :
    ∀ t ∈ Icc a b, 0 ≤ C.b (x t) ∧ 0 ≤ rate F C.b (x t) (command dir u) + α (C.b (x t)) := by
  have hb (t) (ht : t ∈ Icc a b) : DifferentiableAt ℝ C.b (x t) := hd.smooth 0 zero_lt_one _ (hx ht)
  have hcont : ContinuousOn (C.b ∘ x) (Icc a b) :=
    fun t ht ↦ (hb t ht).continuousAt.comp_continuousWithinAt (run.plant t ht).continuousWithinAt
  have mem (t) (ht : t ∈ Icc a b) (hs : 0 ≤ C.b (x t)) :
      (y t, x t - y t, errorRate F A (x t) (y t) (command dir u)) ∈ C.points := by
    obtain ⟨he, hv', hm⟩ := hw t ht
    refine ⟨mem_modelBox_iff.mpr ⟨hy ht, ?_⟩, he, ?_, hv'⟩
    · rw [hc]
      exact hm
    · change 0 ≤ C.b (y t + (x t - y t))
      rwa [add_sub_cancel]
  have safe : ∀ t ∈ Icc a b, 0 ≤ (C.b ∘ x) t := by
    refine nonneg_of_strict_boundary hcont ha ?_
    intro t ht hz
    change C.b (x t) = 0 at hz
    have ht' : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
    refine ⟨rate F C.b (x t) (command dir u),
      (hb t ht').hasFDerivAt.comp_hasDerivWithinAt t (run.plant t ht'), ?_⟩
    have hL : fderiv ℝ C.b (y t + (x t - y t)) ≠ 0 := by
      rw [add_sub_cancel]
      exact differential_ne_zero hd (hx ht')
    have key := hr.trans_lt (h.row_lt (mem t ht' hz.ge) (hv t ht) hL u)
    simpa only [modelCBFValue_errorRate, hz, hα, add_zero] using key
  intro t ht
  have key := hr.trans (h.row_le (mem t ht (safe t ht)) u)
  exact ⟨safe t ht, by simpa only [modelCBFValue_errorRate] using key⟩

/-- Theorem 7.1 with componentwise first contact and the exact extrema of
(7.12)–(7.15). The endpoint uses the old command. Neither existence of a
successor command nor unbounded event times are conclusions of this theorem. -/
theorem theorem71_on_hold (h : Exact C A α dir R) (hr : 0 ≤ R.row u)
    (hα : α 0 = 0) (hc : C.center = y a) (hdeg : MatchesOutput F A C.b D B 1)
    (hx : MapsTo x (Icc a b) D) (hy : MapsTo y (Icc a b) C.X) (ha : 0 ≤ C.b (x a))
    (run : IsJointRunOn F A (fun _ ↦ command dir u) x y (Icc a b))
    (hv : ContinuousOn (fun t ↦ F (x t) (command dir u)) (Icc a b))
    (hi : (observe C.c F A x y (command dir u) a C.w C.v C.s).Inside a)
    (first : FirstAfter (observe C.c F A x y (command dir u) a C.w C.v C.s).Hit a b) :
    ∀ t ∈ Icc a b, 0 ≤ C.b (x t) ∧ 0 ≤ rate F C.b (x t) (command dir u) + α (C.b (x t)) := by
  obtain ⟨hopen, hclosed⟩ := Monitor.bounds_until_first (regular_observe run hv) hi first
  exact h.separate.on_hold hr hα hc hdeg.1 hx hy ha run hclosed fun t ht ↦ (hopen t ht).2.1

/-- A hold with no successor event before a chosen horizon needs no
artificial terminal hit. Joint and separate certified bounds both apply. -/
theorem Bound.no_hit (h : Bound C A α dir R j) (hr : 0 ≤ Robust.robustRow j R.lo R.hi u)
    (hα : α 0 = 0) (hc : C.center = y a) (hd : HasInputDegreeOn F C.b D 1)
    (hx : MapsTo x (Icc a b) D) (hy : MapsTo y (Icc a b) C.X) (ha : 0 ≤ C.b (x a))
    (run : IsJointRunOn F A (fun _ ↦ command dir u) x y (Icc a b))
    (hv : ContinuousOn (fun t ↦ F (x t) (command dir u)) (Icc a b))
    (hi : (observe C.c F A x y (command dir u) a C.w C.v C.s).Inside a)
    (hn : ∀ t ∈ Ioc a b, ¬ (observe C.c F A x y (command dir u) a C.w C.v C.s).Hit t) :
    ∀ t ∈ Icc a b, 0 ≤ C.b (x t) ∧ 0 ≤ rate F C.b (x t) (command dir u) + α (C.b (x t)) := by
  have hi' (t) (ht : t ∈ Icc a b) := Monitor.inside_of_no_hit (regular_observe run hv) hi hn ht
  refine h.on_hold hr hα hc hd hx hy ha run ?_ fun t ht ↦ (hi' t ⟨ht.1, ht.2.le⟩).2.1
  intro t ht
  obtain ⟨he, hd', hs⟩ := hi' t ht
  exact ⟨fun i ↦ (he i).le, fun i ↦ (hd' i).le, fun i ↦ (hs i).le⟩

end SafeAutonomyCBF.EventDriven
