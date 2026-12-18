module

import all Tests.Counterexamples.HighOrderPlant
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 65 to arbitrary candidate-only control in Theorem 4.5

The safety output has degree two and a genuine HOCBF certificate on the
original input interval. A Lipschitz selector of the candidate row drives
the state out of the intermediate level. At the test time the output is
still strictly positive, yet the original hard row is infeasible.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem HighOrderPlant

namespace HighOrderCandidate

noncomputable section

def initial : State := (6, 1)
def r (t : ℝ) := Real.exp (-t / 6)
def signal (t : ℝ) := r t ^ 2
def path (t : ℝ) : State := (6 - 18 * (1 - r t) ^ 2, 3 * r t ^ 2 - 2)
def τ := 6 * Real.log 2

theorem time : 0 < τ ∧ τ = 3 * Real.log 4 := by
  refine ⟨mul_pos (by norm_num) (Real.log_pos (by norm_num)), ?_⟩
  rw [τ, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num
  ring

theorem decay : r τ = 1 / 2 := by
  rw [r, τ, show -(6 * Real.log 2) / 6 = -Real.log 2 by ring,
    Real.exp_neg, Real.exp_log (by norm_num), one_div]

theorem bounds {t : ℝ} (ht : 0 ≤ t) : 0 < r t ∧ r t ≤ 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith)⟩

/-- Even up to the failure time, the original output has a positive margin. -/
theorem positive {t : ℝ} (ht : t ∈ Icc 0 τ) : 3 / 2 ≤ b (path t) := by
  have hl : 1 / 2 ≤ r t := by
    rw [← decay]
    exact Real.exp_le_exp.mpr (by linarith [ht.2])
  have hu := (bounds ht.1).2
  change 3 / 2 ≤ 6 - 18 * (1 - r t) ^ 2
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

/-- Saturate one third of the candidate level to [0,1]. -/
def controller (p : ℝ × State) := max 0 (min ((1 / 3) * (p.2.2 + 2)) 1)

theorem regular : LocallyLipschitz controller := by
  have hp := (LipschitzWith.prod_snd (α := ℝ) (β := ℝ)).comp
    (LipschitzWith.prod_snd (α := ℝ) (β := State))
  exact (((lipschitzWith_smul (β := ℝ) (1 / 3 : ℝ)).comp
    (hp.add (LipschitzWith.const 2))).min_const 1).const_max 0 |>.locallyLipschitz

/-- The feedback is legal and satisfies (4.16) at every candidate-safe
state, including states off the test trajectory. -/
theorem selects (t : ℝ) (z : State) (hz : 0 ≤ φ z) :
    controller (t, z) ∈ S.safeInputs φ id z := by
  have h : 0 ≤ z.2 + 2 := hz
  have hl : 0 ≤ controller (t, z) := le_max_left _ _
  refine ⟨⟨neg_one_lt_zero.le.trans hl, max_le zero_le_one (min_le_right _ _)⟩, ?_⟩
  rw [candidate_row, sub_nonneg]
  exact max_le h ((min_le_left _ _).trans (by linarith))

theorem active {t : ℝ} (ht : 0 ≤ t) : controller (t, path t) = signal t := by
  have hr := bounds ht
  have he : (1 / 3) * ((path t).2 + 2) = signal t := by
    dsimp [path, signal]
    ring
  change max 0 (min ((1 / 3) * ((path t).2 + 2)) 1) = _
  have hu : signal t ≤ 1 := by
    unfold signal
    nlinarith [hr.1, hr.2]
  rw [he, min_eq_left hu, max_eq_right (show 0 ≤ signal t from sq_nonneg _)]

theorem admissible {t : ℝ} (ht : 0 ≤ t) :
    0 < φ (path t) ∧ signal t ∈ S.safeInputs φ id (path t) := by
  have hp : 0 < φ (path t) := by
    change 0 < 3 * r t ^ 2 - 2 + 2
    nlinarith [(bounds ht).1]
  rw [← active ht]
  exact ⟨hp, selects _ _ hp.le⟩

theorem velocity (t : ℝ) :
    HasDerivAt path ((path t).2 - (path t).1 / 6, -signal t) t := by
  have hr : HasDerivAt r (r t * (-1 / 6)) t :=
    ((hasDerivAt_id' t).neg.div_const 6).exp
  have hx := (((hr.const_sub 1).pow 2).const_mul 18).const_sub 6
  have hy := ((hr.pow 2).const_mul 3).sub_const 2
  convert! hx.prodMk hy using 1
  ext <;> dsimp [path, signal] <;> ring

theorem solution : IsSolution (S.closedLoop controller) path := by
  intro t ht
  rw [dynamics, active ht]
  exact (velocity t).hasDerivWithinAt

theorem signal_solution : IsSolution (S.closedLoop fun p ↦ signal p.1) path := by
  intro t _
  rw [dynamics]
  exact (velocity t).hasDerivWithinAt

theorem start :
    path 0 = initial ∧ initial ∈ S.hocbfRegion (b ∘ Prod.snd) α 2 0 ∧
    B initial = 2 ∧ φ initial = 3 ∧
    controller (0, initial) ∈ S.hocbfInputs (b ∘ Prod.snd) α 2 (0, initial) ∧
    controller (0, initial) ∈ S.safeInputs B αf initial ∧
    controller (0, initial) ∈ S.safeInputs φ id initial := by
  have h : path 0 = initial := by norm_num [path, initial, r]
  have hu : controller (0, initial) = 1 := by norm_num [controller, initial]
  have hone : (1 : ℝ) ∈ S.inputs := ⟨neg_one_lt_zero.le.trans zero_le_one, le_rfl⟩
  refine ⟨h, region.mpr (by norm_num [initial]), by norm_num [B, initial],
    by norm_num [φ, initial], ?_, ?_, selects _ _ (by norm_num [φ, initial])⟩
  · rw [hu]
    exact ⟨hone, by rw [value]; norm_num [initial]⟩
  · rw [hu]
    exact ⟨hone, by rw [feasibility_row]; norm_num [initial]⟩

theorem event :
    b (path τ) = 3 / 2 ∧ S.autonomousPsi b α 1 (path τ) = -5 / 4 ∧
    B (path τ) = -1 / 4 ∧ φ (path τ) = 3 / 4 ∧ signal τ = 1 / 4 := by
  rw [first]
  norm_num [b, B, φ, signal, path, decay]

/-- The trajectory has left the intermediate HOCBF level, even though
the output and the state candidate are positive. Both row conventions fail. -/
theorem lost :
    path τ ∉ S.hocbfRegion (b ∘ Prod.snd) α 2 τ ∧
    ¬ (S.hocbfInputs (b ∘ Prod.snd) α 2 (τ, path τ)).Nonempty ∧
    ¬ (S.bookInputs (b ∘ Prod.snd) α 2 (τ, path τ)).Nonempty := by
  have hy : (path τ).2 = -5 / 4 := by norm_num [path, decay]
  refine ⟨fun h ↦ ?_, ?_, ?_⟩
  · linarith [(region.mp h).2]
  · rintro ⟨u, hu, hr⟩
    rw [value] at hr
    change 0 ≤ (path τ).2 - u at hr
    linarith [show -1 ≤ u from hu.1]
  · rintro ⟨u, hu, hr⟩
    rw [book_value] at hr
    change 0 ≤ (path τ).2 - u at hr
    linarith [show -1 ≤ u from hu.1]

/-- Counterexample 65 tests the universal controller quantifier. The
candidate is valid, the closed loop exists, and capping the controller
even gives a selector on the entire candidate-safe set. -/
theorem counterexample65 :
    S.HasRelativeDegreeOn b X 2 ∧ S.IsHOCBFWith (b ∘ Prod.snd) α 2 0 ∧
    S.IsBookHOCBFWith (b ∘ Prod.snd) α 2 0 ∧
    S.IsFeasibilityCorner (S.autonomousPsi b α 1) X (-1) ∧
    S.feasibilityBarrier (S.autonomousPsi b α 1) (α 1) (-1) = B ∧
    S.HasRelativeDegreeOn B X 1 ∧ S.IsCBFWith B αf ∧ S.IsCBFWith φ id ∧
    S.CandidateConditions (S.autonomousPsi b α 1) (α 1) (-1) αf X φ 1 ∧
    (∀ z, 0 ≤ S.lieF φ z ∧ S.lieG φ z = (1 : ℝ) • S.lieG (S.lieF b) z) ∧
    path 0 = initial ∧ initial ∈ S.hocbfRegion (b ∘ Prod.snd) α 2 0 ∧
    0 < B initial ∧ 0 < φ initial ∧
    controller (0, initial) ∈ S.hocbfInputs (b ∘ Prod.snd) α 2 (0, initial) ∧
    controller (0, initial) ∈ S.safeInputs B αf initial ∧
    LocallyLipschitz controller ∧ IsSolution (S.closedLoop controller) path ∧
    (∀ t z, 0 ≤ φ z → controller (t, z) ∈ S.safeInputs φ id z) ∧
    (∀ t ≥ 0, 0 < φ (path t) ∧ controller (t, path t) ∈ S.safeInputs φ id (path t)) ∧
    0 < τ ∧ (∀ t ∈ Icc 0 τ, 3 / 2 ≤ b (path t)) ∧
    B (path τ) = -1 / 4 ∧
    ¬ (S.hocbfInputs (b ∘ Prod.snd) α 2 (τ, path τ)).Nonempty := by
  obtain ⟨h, hi, hf, hp, hk, hu, _⟩ := start
  rw [first]
  exact ⟨degree, certificate 0, book_certificate 0, corner, barrier, degree_B,
    barrier_certificate, candidate_certificate, conditions, alignment, h, hi,
    by rw [hf]; norm_num, by rw [hp]; norm_num, hk, hu, regular, solution, selects,
    fun t ht ↦ by rw [active ht]; exact admissible ht, time.1, fun _ ht ↦ positive ht,
    event.2.2.1, lost.2.1⟩

/-- From the very same state, u = 0 is an equilibrium satisfying all
three constraints. The loss above depends on the controller actually used. -/
theorem equilibrium :
    IsSolution (S.closedLoop fun _ ↦ 0) (fun _ ↦ initial) ∧
    ∀ t ≥ 0, initial ∈ S.hocbfRegion (b ∘ Prod.snd) α 2 t ∧
      (0 : ℝ) ∈ S.hocbfInputs (b ∘ Prod.snd) α 2 (t, initial) ∧
      (0 : ℝ) ∈ S.safeInputs B αf initial ∧ (0 : ℝ) ∈ S.safeInputs φ id initial := by
  constructor
  · intro t _
    rw [dynamics, show (initial.2 - initial.1 / 6, -(0 : ℝ)) = (0 : State) by
      ext <;> norm_num [initial]]
    exact hasDerivWithinAt_const _ _ _
  · intro t _
    refine ⟨region.mpr (by norm_num [initial]), ⟨zero, ?_⟩, ⟨zero, ?_⟩, ⟨zero, ?_⟩⟩
    · norm_num [value, initial]
    · norm_num [feasibility_row, initial]
    · norm_num [candidate_row, initial]

/-- The feedback realizes exactly the proposed exponential command. -/
theorem command {t : ℝ} (ht : 0 ≤ t) :
    controller (t, path t) = Real.exp (-t / 3) := by
  rw [active ht, signal, r, sq, ← Real.exp_add]
  congr 1
  ring

end

end HighOrderCandidate
