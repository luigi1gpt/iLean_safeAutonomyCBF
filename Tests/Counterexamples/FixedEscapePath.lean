module

import all Tests.Counterexamples.FixedEscapeModel
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Escape at one and exact coverage for counterexample 155

Outside [0,1) the total Lean function x is not asserted to be a trajectory.
In fact no admissible input can produce a classical run from this initial
condition on the closed interval [0,1].
-/

open Set Filter SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven SafeAutonomyCBF.SampledData
open scoped Topology

namespace Counterexamples.FixedEscape

noncomputable section

def τ : Schedule where
  tick n := n / ((n : ℝ) + 1)
  strict := by
    apply strictMono_nat_of_lt_succ
    intro n
    push_cast
    field_simp
    linarith

theorem start : τ.tick 0 = 0 := by norm_num [τ]

theorem below (n : ℕ) : τ.tick n < 1 :=
  (div_lt_one (by positivity : 0 < (n : ℝ) + 1)).mpr (lt_add_one _)

theorem gap (n : ℕ) :
    τ.tick (n + 1) - τ.tick n = 1 / (((n : ℝ) + 1) * (n + 2)) := by
  simp only [τ, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
  field_simp
  ring

theorem limit : Tendsto τ.tick atTop (𝓝 1) := by
  have h : τ.tick = fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1) := by
    funext n
    change (n : ℝ) / (n + 1) = _
    field_simp
    ring
  rw [h]
  simpa only [sub_zero] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1

theorem covers_iff {I : Set ℝ} : τ.Covers I ↔ I ⊆ Ico 0 1 := by
  constructor
  · intro hc t ht
    obtain ⟨n, hl, hr⟩ := hc t ht
    exact ⟨start ▸ (τ.strict.monotone (Nat.zero_le n)).trans hl, hr.trans_lt (below _)⟩
  · intro sub t ht
    obtain ⟨h₀, h₁⟩ := sub ht
    obtain ⟨k, hk⟩ := (limit.eventually (lt_mem_nhds h₁)).exists
    obtain ⟨n, _, hn⟩ := τ.cover_prefix k (t := t)
      ⟨start.symm ▸ h₀, (hk.trans (τ.strict k.lt_succ_self)).le⟩
    exact ⟨n, hn⟩

theorem misses : ¬ τ.Covers (Icc 0 1) ∧ ¬ τ.Covers (Ici 0) :=
  ⟨fun h ↦ lt_irrefl _ ((covers_iff.mp h) (right_mem_Icc.mpr zero_le_one)).2,
    fun h ↦ lt_irrefl _ ((covers_iff.mp h) (mem_Ici.mpr zero_le_one)).2⟩

def aux (t : ℝ) := (1 - t)⁻¹
def x (t : ℝ) := center (aux t)

theorem initial : x 0 = center 1 := by simp [x, aux]

theorem sampled (n : ℕ) : aux (τ.tick n) = n + 1 := by
  change (1 - (n : ℝ) / (n + 1))⁻¹ = _
  rw [inv_eq_iff_eq_inv]
  field_simp
  ring

theorem aux_strict : StrictMonoOn aux (Iio 1) := by
  intro t _ s hs h
  exact (inv_lt_inv₀ (sub_pos.mpr (h.trans hs)) (sub_pos.mpr hs)).mpr
    (sub_lt_sub_left h 1)

theorem escape : Tendsto aux (𝓝[<] 1) atTop := by
  have h : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [id_eq, sub_self] using
        (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)).const_sub 1
    · exact eventually_mem_nhdsWithin.mono (fun _ ht ↦ sub_pos.mpr ht)
  exact tendsto_inv_nhdsGT_zero.comp h

theorem no_extension : ¬ ∃ y : ℝ → E, ContinuousOn y (Icc 0 1) ∧ EqOn y x (Ico 0 1) := by
  rintro ⟨y, hy, he⟩
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image ((c 2).continuous.comp_continuousOn hy)
  obtain ⟨n, hn⟩ := exists_nat_gt B
  have hn₀ : 0 ≤ τ.tick n := start ▸ τ.strict.monotone (Nat.zero_le n)
  have h := hB (mem_image_of_mem _ (show τ.tick n ∈ Icc (0 : ℝ) 1 from ⟨hn₀, (below _).le⟩))
  rw [Function.comp_apply, he ⟨hn₀, below _⟩] at h
  change aux (τ.tick n) ≤ B at h
  rw [sampled] at h
  linarith

theorem daux {t : ℝ} (ht : t < 1) : HasDerivAt aux (aux t ^ 2) t := by
  simpa only [aux, Pi.inv_def, neg_neg, one_div, inv_pow] using!
    ((hasDerivAt_id' t).const_sub 1).inv (sub_pos.mpr ht).ne'

theorem dx {t : ℝ} (ht : t < 1) : HasDerivAt x (field sys (x t) 0) t := by
  have hx : x = fun s ↦ center 0 + aux s • vec 0 0 1 := by
    funext s
    ext i
    fin_cases i <;> simp [x, center, vec]
  have hf : field sys (x t) 0 = (0 : E) + aux t ^ 2 • vec 0 0 1 := by
    rw [field_eq]
    ext i
    fin_cases i <;> simp [x, center, vec]
  rw [hf, hx]
  exact (hasDerivAt_const t (center 0)).add ((daux ht).smul_const (vec 0 0 1))

theorem input : (0 : ℝ) ∈ sys.inputs := by
  change (0 : ℝ) ∈ box.inputs
  rw [box, InputBox.mem_scalar]
  exact ⟨le_rfl, zero_le_one⟩

theorem joint_run {T : Set ℝ} (hT : T ⊆ Iio 1) :
    IsJointRunOn (field sys) sys (fun _ ↦ 0) x x T :=
  ⟨fun _ _ ↦ input, fun _ ht ↦ (dx (hT ht)).hasDerivWithinAt,
    fun _ ht ↦ (dx (hT ht)).hasDerivWithinAt⟩

/-- Upper bound valid even for nonzero admissible control. The third coordinate
stays positive and its reciprocal plus elapsed time cannot increase. -/
theorem horizon {b : ℝ} (hb : 0 ≤ b) {z : ℝ → E} {u : ℝ → ℝ}
    (h₀ : z 0 = center 1) (hu : ∀ t ∈ Icc 0 b, u t ∈ sys.inputs)
    (hz : IsSolutionOn (fun p ↦ field sys p.2 (u p.1)) z (Icc 0 b)) : b < 1 := by
  let y := c 2 ∘ z
  have init : y 0 = 1 := by rw [show y 0 = c 2 (z 0) from rfl, h₀]; rfl
  have dy (t : ℝ) (ht : t ∈ Icc 0 b) :
      HasDerivWithinAt y (y t ^ 2 + u t) (Icc 0 b) t := by
    have h := (c 2).hasFDerivAt.comp_hasDerivWithinAt t (hz t ht)
    change HasDerivWithinAt y (c 2 (field sys (z t) (u t))) (Icc 0 b) t at h
    rw [field_eq] at h
    exact h
  have nonneg (t : ℝ) (ht : t ∈ Icc 0 b) : 0 ≤ u t := ((InputBox.mem_scalar).mp (hu t ht)).1
  have mono : MonotoneOn y (Icc 0 b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 b)
      (fun t ht ↦ (dy t ht).continuousWithinAt)
      (f' := fun t ↦ y t ^ 2 + u t)
      (fun t ht ↦ (dy t (interior_subset ht)).mono interior_subset)
    exact fun t ht ↦ add_nonneg (sq_nonneg _) (nonneg t (interior_subset ht))
  have pos (t : ℝ) (ht : t ∈ Icc 0 b) : 0 < y t := by
    exact lt_of_lt_of_le (init.symm ▸ zero_lt_one : 0 < y 0) (mono ⟨le_rfl, hb⟩ ht ht.1)
  have dg (t : ℝ) (ht : t ∈ Icc 0 b) :
      HasDerivWithinAt (fun s ↦ (y s)⁻¹ + s)
        (-(y t ^ 2 + u t) / y t ^ 2 + 1) (Icc 0 b) t :=
    ((dy t ht).inv (pos t ht).ne').add (hasDerivAt_id' t).hasDerivWithinAt
  have anti : AntitoneOn (fun s ↦ (y s)⁻¹ + s) (Icc 0 b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 b)
      (fun t ht ↦ (dg t ht).continuousWithinAt)
      (f' := fun t ↦ -(y t ^ 2 + u t) / y t ^ 2 + 1)
      (fun t ht ↦ (dg t (interior_subset ht)).mono interior_subset)
    intro t ht
    have hp := pos t (interior_subset ht)
    field_simp
    linarith [nonneg t (interior_subset ht)]
  have h := anti ⟨le_rfl, hb⟩ ⟨hb, le_rfl⟩ hb
  simp only [init, inv_one, add_zero] at h
  exact lt_of_lt_of_le (lt_add_of_pos_left _ (inv_pos.mpr (pos b ⟨hb, le_rfl⟩))) h

theorem horizon_iff {b : ℝ} (hb : 0 ≤ b) :
    (∃ (z : ℝ → E) (u : ℝ → ℝ), z 0 = center 1 ∧
      (∀ t ∈ Icc 0 b, u t ∈ sys.inputs) ∧
      IsSolutionOn (fun p ↦ field sys p.2 (u p.1)) z (Icc 0 b)) ↔ b < 1 := by
  constructor
  · rintro ⟨_, _, h₀, hu, hz⟩
    exact horizon hb h₀ hu hz
  · exact fun h ↦ ⟨x, fun _ ↦ 0, initial, fun _ _ ↦ input,
      (joint_run (T := Icc 0 b) (fun _ ht ↦ ht.2.trans_lt h)).plant⟩

end

end Counterexamples.FixedEscape
