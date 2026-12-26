module

public import ILeanSafeAutonomyCBF.Adaptive.RelaxationProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-! # Sharp frozen feasibility thresholds for matched second-order gap chains

The low-level domain does not include feasibility of the terminal rows.
A speed-dependent lower bound on the margin is sharp at a closing state.
Physical acceleration and admissible speeds are parameters of the test.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.RACBF.Gap

/-- The four low-level inequalities, without any input feasibility assumption. -/
def Qualified (k ra ρ b s r q : ℝ) : Prop :=
  r ≤ b ∧ 0 ≤ level k ρ b s r q ∧ ra ≤ r ∧ 0 ≤ q + k * (r - ra)

/-- Strictness concerns only the two chains, not the speed interval. -/
def StrictQualified (k ra ρ b s r q : ℝ) : Prop :=
  r < b ∧ 0 < level k ρ b s r q ∧ ra < r ∧ 0 < q + k * (r - ra)

/-- Lower envelope when the least available acceleration is a function of speed. -/
def floorMargin (k ρ σ vp : ℝ) (a : ℝ → ℝ) (v : ℝ) :=
  k * (vp - v - ρ) - σ - a v

/-- Each state may use its own feasible decision. -/
def CoversDomain (I : Set ℝ) (k ra ρ vp : ℝ) (F : ℝ → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ v ∈ I, ∀ b r q, Qualified k ra ρ b (vp - v) r q → F v b r q

def CoversStrict (I : Set ℝ) (k ra ρ vp : ℝ) (F : ℝ → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ v ∈ I, ∀ b r q, StrictQualified k ra ρ b (vp - v) r q → F v b r q

variable {I : Set ℝ} {k j ra ρ σ vp V v b s r q : ℝ} {a : ℝ → ℝ}
  {F : ℝ → ℝ → ℝ → ℝ → Prop}

theorem StrictQualified.qualified (h : StrictQualified k ra ρ b s r q) :
    Qualified k ra ρ b s r q :=
  ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩

/-- The exact excess above the speed envelope is the sum of both first
levels multiplied by their common terminal gain. -/
theorem margin_identity (k j ra ρ σ vp v b r q : ℝ) (a : ℝ → ℝ) :
    cap k j k j ra ρ σ b (vp - v) r q - a v =
      floorMargin k ρ σ vp a v +
        j * (level k ρ b (vp - v) r q + (q + k * (r - ra))) := by
  rw [matched]
  unfold level floorMargin
  ring

theorem margin_lower (hj : 0 ≤ j) (h : Qualified k ra ρ b (vp - v) r q) :
    floorMargin k ρ σ vp a v ≤ cap k j k j ra ρ σ b (vp - v) r q - a v := by
  rw [margin_identity]
  exact le_add_of_nonneg_right (mul_nonneg hj (add_nonneg h.2.1 h.2.2.2))

/-- Equality requires both first levels to vanish when the gain is positive. -/
theorem margin_eq_iff (hj : 0 < j) (h : Qualified k ra ρ b (vp - v) r q) :
    cap k j k j ra ρ σ b (vp - v) r q - a v = floorMargin k ρ σ vp a v ↔
      level k ρ b (vp - v) r q = 0 ∧ q + k * (r - ra) = 0 := by
  rw [margin_identity, add_eq_left, mul_eq_zero, or_iff_right hj.ne']
  exact ⟨fun he ↦ ⟨by linarith [h.2.1, h.2.2.2], by linarith [h.2.1, h.2.2.2]⟩,
    fun he ↦ by rw [he.1, he.2, add_zero]⟩

/-- At nonpositive tightened relative speed the lower envelope is attained. -/
theorem boundary_state (hk : 0 < k) (hd : vp - V - ρ ≤ 0) (ra j σ : ℝ) (a : ℝ → ℝ) :
    let b₀ := ra - (vp - V - ρ) / k
    Qualified k ra ρ b₀ (vp - V) ra 0 ∧
      cap k j k j ra ρ σ b₀ (vp - V) ra 0 - a V = floorMargin k ρ σ vp a V := by
  intro b₀
  have h₀ : level k ρ b₀ (vp - V) ra 0 = 0 := by
    unfold level b₀
    linarith [mul_div_cancel₀ (vp - V - ρ) hk.ne']
  have hj₀ : (0 : ℝ) + k * (ra - ra) = 0 := by ring
  refine ⟨⟨sub_nonpos.mp ?_, h₀.ge, le_rfl, hj₀.ge⟩, ?_⟩
  · unfold b₀
    linarith [div_nonpos_of_nonpos_of_nonneg hd hk.le]
  · rw [margin_identity, h₀, hj₀, add_zero, mul_zero, add_zero]

/-- When the speed envelope is minimized at a closing state in the domain,
its value is the actual least joint margin over all qualified states. -/
theorem margin_minimum (hk : 0 < k) (hj : 0 ≤ j) (hV : V ∈ I)
    (hd : vp - V - ρ ≤ 0)
    (hmin : ∀ v ∈ I, floorMargin k ρ σ vp a V ≤ floorMargin k ρ σ vp a v) (ra : ℝ) :
    IsLeast {m : ℝ | ∃ v ∈ I, ∃ b r q, Qualified k ra ρ b (vp - v) r q ∧
        cap k j k j ra ρ σ b (vp - v) r q - a v = m}
      (floorMargin k ρ σ vp a V) := by
  refine ⟨⟨V, hV, _, ra, 0, boundary_state hk hd ra j σ a⟩, ?_⟩
  rintro _ ⟨v, hv, b, r, q, h, rfl⟩
  exact (hmin v hv).trans (margin_lower hj h)

/-- A negative envelope persists with both zeroth and both first levels
strictly positive. Raise each first level by one quarter of the deficit
divided by the common terminal gain. -/
theorem strict_failure (hk : 0 < k) (hj : 0 < j) (hd : vp - V - ρ ≤ 0)
    (hneg : floorMargin k ρ σ vp a V < 0) (ra : ℝ) :
    ∃ b r q, StrictQualified k ra ρ b (vp - V) r q ∧
      cap k j k j ra ρ σ b (vp - V) r q < a V := by
  let ε := -floorMargin k ρ σ vp a V / (4 * j)
  have he : 0 < ε := div_pos (neg_pos.mpr hneg) (by linarith)
  have hε : 4 * j * ε = -floorMargin k ρ σ vp a V :=
    mul_div_cancel₀ _ (by linarith : 4 * j ≠ 0)
  let z := ra + ε / k
  let x := z + (ε - (vp - V - ρ)) / k
  have hH : level k ρ x (vp - V) z 0 = ε := by
    unfold level x
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hk.ne']
    ring
  have hJ : (0 : ℝ) + k * (z - ra) = ε := by
    unfold z
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hk.ne', zero_add]
  have hx : z < x := lt_add_of_pos_right _ (div_pos (by linarith) hk)
  have hz : ra < z := lt_add_of_pos_right _ (div_pos he hk)
  refine ⟨x, z, 0, ⟨hx, hH.symm ▸ he, hz, hJ.symm ▸ he⟩, sub_neg.mp ?_⟩
  rw [margin_identity, hH, hJ]
  linarith

/-- An exact pointwise projection lifts to a uniform necessary and
sufficient condition. The decision is chosen after the state is known. -/
theorem uniform_iff (hk : 0 < k) (hj : 0 < j) (hV : V ∈ I) (hd : vp - V - ρ ≤ 0)
    (hmin : ∀ v ∈ I, floorMargin k ρ σ vp a V ≤ floorMargin k ρ σ vp a v)
    (hf : ∀ v ∈ I, ∀ b r q, F v b r q ↔ a v ≤ cap k j k j ra ρ σ b (vp - v) r q) :
    CoversDomain I k ra ρ vp F ↔ 0 ≤ floorMargin k ρ σ vp a V := by
  constructor
  · intro h
    obtain ⟨h₀, he⟩ := boundary_state hk hd ra j σ a
    rw [← he]
    exact sub_nonneg.mpr ((hf V hV _ _ _).mp (h V hV _ _ _ h₀))
  · intro h v hv b r q hq
    exact (hf v hv b r q).mpr (sub_nonneg.mp ((h.trans (hmin v hv)).trans
      (margin_lower hj.le hq)))

/-- Excluding equality in all four low-level inequalities leaves the same
threshold. It is no longer necessary for the minimum to be attained there. -/
theorem uniform_strict_iff (hk : 0 < k) (hj : 0 < j) (hV : V ∈ I) (hd : vp - V - ρ ≤ 0)
    (hmin : ∀ v ∈ I, floorMargin k ρ σ vp a V ≤ floorMargin k ρ σ vp a v)
    (hf : ∀ v ∈ I, ∀ b r q, F v b r q ↔ a v ≤ cap k j k j ra ρ σ b (vp - v) r q) :
    CoversStrict I k ra ρ vp F ↔ 0 ≤ floorMargin k ρ σ vp a V := by
  constructor
  · intro h
    by_contra! hneg
    obtain ⟨b, r, q, hq, hlt⟩ := strict_failure hk hj hd hneg ra
    exact hlt.not_ge ((hf V hV b r q).mp (h V hV b r q hq))
  · intro h v hv b r q hq
    exact (uniform_iff hk hj hV hd hmin hf).mpr h v hv b r q hq.qualified

end SafeAutonomyCBF.RACBF.Gap
