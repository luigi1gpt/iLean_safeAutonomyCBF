module

public import ILeanSafeAutonomyCBF.Dynamics.Trajectory
public import Mathlib.Basic.Real.Sign
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-!
# Classical holds starting at rest with signed resistance (§7.3)

The literal force law uses `Real.sign 0 = 0`. The initial right derivative
therefore sees no Coulomb term. At any nonzero speed the term has fixed
positive magnitude. No continuity of the derivative is assumed.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace SafeAutonomyCBF.EventDriven.Gap

/-- A classical solution starting at rest requires balance at rest.
The right endpoint can be omitted, but the initial derivative is essential. -/
theorem signed_rest_balance {a b c : ℝ} (hab : a < b) (hc : 0 < c)
    {g v : ℝ → ℝ} (hg : ContinuousAt g 0) (hv : v a = 0)
    (run : IsSolutionOn (fun p ↦ g p.2 - c * Real.sign p.2) v (Ico a b)) :
    g 0 = 0 := by
  by_contra hn
  have hI : Ico a b ∈ 𝓝[>] a := mem_of_superset (Ioo_mem_nhdsGT hab) Ioo_subset_Ico_self
  have hd : HasDerivWithinAt v (g 0) (Ioi a) a := by
    simpa [hv] using (run a ⟨le_rfl, hab⟩).mono_of_mem_nhdsWithin hI
  have hs := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hd
  have hv' : Tendsto v (𝓝[>] a) (𝓝 0) := by
    simpa [hv] using hd.continuousWithinAt.tendsto
  have hg' : Tendsto (fun t ↦ g (v t)) (𝓝[>] a) (𝓝 (g 0)) := hg.tendsto.comp hv'
  -- In a short interval every secant is nonzero and both estimates are strict.
  have near : ∀ᶠ t in 𝓝[>] a, slope v a t ≠ 0 ∧ |slope v a t - g 0| < c / 2 ∧
      |g (v t) - g 0| < c / 2 ∧ t < b := by
    filter_upwards [hs.eventually (eventually_ne_nhds hn),
      hs (Metric.ball_mem_nhds _ (half_pos hc)),
      hg' (Metric.ball_mem_nhds _ (half_pos hc)), hI] with t h0 h1 h2 h3
    exact ⟨h0, by simpa [Metric.mem_ball, Real.dist_eq] using h1,
      by simpa [Metric.mem_ball, Real.dist_eq] using h2, h3.2⟩
  obtain ⟨z, hz, sub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp near
  have hz' := sub (show z ∈ Ioc a z from ⟨hz, le_rfl⟩)
  have run' := run.mono (show Icc a z ⊆ Ico a b from
    fun _ ht ↦ ⟨ht.1, ht.2.trans_lt hz'.2.2.2⟩)
  obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope v
    (fun t ↦ g (v t) - c * Real.sign (v t)) hz
    (fun t ht ↦ (run' t ht).continuousWithinAt)
    (fun t ht ↦ (run' t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  rw [← slope_def_field] at he
  have hy' := sub (Ioo_subset_Ioc_self hy)
  have hny : v y ≠ 0 := by
    intro h
    exact hy'.1 (by simp [slope_def_field, hv, h])
  -- At the mean value point the discrepancy has magnitude exactly c.
  obtain ⟨l, r⟩ := abs_lt.mp hz'.2.1
  obtain ⟨l', r'⟩ := abs_lt.mp hy'.2.2.1
  rcases hny.lt_or_gt with h | h
  · rw [Real.sign_of_neg h] at he
    linarith only [he, r, l']
  · rw [Real.sign_of_pos h] at he
    linarith only [he, l, r']

/-- Exact existence criterion for a frozen signed scalar velocity field.
The balanced case has the constant zero solution. -/
theorem signed_rest_iff {a b c : ℝ} (hab : a < b) (hc : 0 < c)
    {g : ℝ → ℝ} (hg : ContinuousAt g 0) :
    (∃ v : ℝ → ℝ, v a = 0 ∧
      IsSolutionOn (fun p ↦ g p.2 - c * Real.sign p.2) v (Icc a b)) ↔ g 0 = 0 := by
  constructor
  · rintro ⟨v, hv, run⟩
    exact signed_rest_balance hab hc hg hv (run.mono Ico_subset_Icc_self)
  · intro h
    refine ⟨fun _ ↦ 0, rfl, ?_⟩
    intro t _
    simpa [h] using (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt (s := Icc a b)

/-- The same test for a speed and gap pair with frozen effective leader speed
`q`. A balanced stationary follower has gap `z + (t - a) * q`. -/
theorem signed_gap_rest_iff {a b c : ℝ} (hab : a < b) (hc : 0 < c)
    {g : ℝ → ℝ} (hg : ContinuousAt g 0) (z q : ℝ) :
    (∃ x : ℝ → ℝ × ℝ, x a = (0, z) ∧ IsSolutionOn
      (fun p ↦ (g p.2.1 - c * Real.sign p.2.1, q - p.2.1)) x (Icc a b)) ↔ g 0 = 0 := by
  constructor
  · rintro ⟨x, hx, run⟩
    refine (signed_rest_iff hab hc hg).mp ⟨fun t ↦ (x t).1, congrArg Prod.fst hx, ?_⟩
    intro t ht
    exact (hasFDerivAt_fst (𝕜 := ℝ) (p := x t)).comp_hasDerivWithinAt t (run t ht)
  · intro h
    refine ⟨fun t ↦ (0, z + (t - a) * q), by simp, ?_⟩
    intro t _
    have hz := (((hasDerivAt_id' t).sub_const a).mul_const q).const_add z
    simpa [h] using ((hasDerivAt_const t (0 : ℝ)).prodMk hz).hasDerivWithinAt (s := Icc a b)

end SafeAutonomyCBF.EventDriven.Gap
