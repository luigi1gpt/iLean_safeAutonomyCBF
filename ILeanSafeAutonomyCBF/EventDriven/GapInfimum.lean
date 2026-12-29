module

public import ILeanSafeAutonomyCBF.EventDriven.GapProgram
public import Mathlib.Basic.Real.Sign
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-! # Signed resistance on a speed interval approaching rest from below

When the linear drag coefficient divided by the mass is at most two, the
negative branch has an open lower end at the left limit at rest. Compare
that limit with the positive branch to decide attainment on the whole box.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace SafeAutonomyCBF.EventDriven.Gap

/-- Local normalized drag law. Here `c = f₀ / M`, `d = 2 - f₁ / M`, `k = f₂ / M`.
The upper speed endpoint can equal zero. -/
structure CrossingDrag (A : Model) (B : Box) (c d k : ℝ) : Prop where
  left : B.v - B.sv < 0
  right : 0 ≤ B.v + B.sv
  hc : 0 < c
  hd : 0 ≤ d
  hk : 0 < k
  normalized : ∀ y ∈ B.speeds, A.drag y / A.mass - 2 * y = c * Real.sign y - d * y + k * y ^ 2

/-- Vertex of the positive branch clipped to the upper speed bound. -/
def Box.rightVertex (B : Box) (d k : ℝ) := min (B.v + B.sv) (d / (2 * k))

/-- Minimum of the continuously extended right branch, including its value
`c` at zero. The signed law itself has value zero there. -/
def Box.rightFloor (B : Box) (c d k : ℝ) :=
  c - d * B.rightVertex d k + k * (B.rightVertex d k) ^ 2

variable {A : Model} {B : Box}

namespace CrossingDrag

variable {c d k y : ℝ} (H : CrossingDrag A B c d k)

include H

private theorem left_strict (hy : y ∈ B.speeds) (hn : y ≤ 0) :
    -c < A.drag y / A.mass - 2 * y := by
  rw [H.normalized y hy]
  rcases hn.eq_or_lt with rfl | h
  · simpa using H.hc
  rw [Real.sign_of_neg h]
  linarith only [mul_nonpos_of_nonneg_of_nonpos H.hd hn, mul_pos H.hk (sq_pos_of_ne_zero h.ne)]

private theorem right_le (hy : y ∈ B.speeds) (hp : 0 < y) :
    B.rightFloor c d k ≤ A.drag y / A.mass - 2 * y := by
  have h₂ : 0 < 2 * k := mul_pos two_pos H.hk
  let r := B.rightVertex d k
  have hgrad : 0 ≤ (2 * k * r - d) * (y - r) := by
    unfold r Box.rightVertex
    rcases le_total (B.v + B.sv) (d / (2 * k)) with h | h
    · rw [min_eq_left h]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ((le_div_iff₀' h₂).mp h))
        (sub_nonpos.mpr hy.2)
    rw [min_eq_right h, mul_div_cancel₀ _ h₂.ne']
    simp
  rw [H.normalized y hy, Real.sign_of_pos hp]
  unfold Box.rightFloor
  linarith only [hgrad, mul_nonneg H.hk.le (sq_nonneg (y - r))]

/-- Every lower bound on the signed values also bounds their one-sided limit. -/
private theorem left_limit {x : ℝ} (hx : ∀ y ∈ B.speeds, x ≤ A.drag y / A.mass - 2 * y) :
    x ≤ -c := by
  have hc : Continuous (fun y : ℝ ↦ -c - d * y + k * y ^ 2) := by fun_prop
  have ht : Tendsto (fun y : ℝ ↦ -c - d * y + k * y ^ 2) (𝓝[<] 0) (𝓝 (-c)) := by
    simpa using (hc.continuousWithinAt (x := 0) (s := Iio 0)).tendsto
  apply ge_of_tendsto ht
  filter_upwards [Ico_mem_nhdsLT H.left] with y hy
  have hv : y ∈ B.speeds := ⟨hy.1, hy.2.le.trans H.right⟩
  simpa [H.normalized y hv, Real.sign_of_neg hy.2] using hx y hv

private theorem lower (hy : y ∈ B.speeds) :
    min (-c) (B.rightFloor c d k) ≤ A.drag y / A.mass - 2 * y := by
  rcases le_or_gt y 0 with hn | hp
  · exact min_le_of_left_le (H.left_strict hy hn).le
  exact min_le_of_right_le (H.right_le hy hp)

private theorem attained (h : B.rightFloor c d k ≤ -c) :
    B.rightVertex d k ∈ B.speeds ∧
    A.drag (B.rightVertex d k) / A.mass - 2 * B.rightVertex d k = B.rightFloor c d k := by
  have hn : 0 ≤ B.rightVertex d k := le_min H.right (div_nonneg H.hd (mul_pos two_pos H.hk).le)
  have hp : 0 < B.rightVertex d k := by
    apply hn.lt_of_ne
    intro hz
    simp [Box.rightFloor, ← hz] at h
    linarith [H.hc]
  have hr : B.rightVertex d k ∈ B.speeds := ⟨H.left.le.trans hn, min_le_left _ _⟩
  exact ⟨hr, by rw [H.normalized _ hr, Real.sign_of_pos hp, mul_one]; rfl⟩

/-- The smaller of the left limit and the clipped right value is exact,
even if the box contains no minimizing speed. -/
theorem isGLB :
    IsGLB ((fun v ↦ A.drag v / A.mass - 2 * v) '' B.speeds) (min (-c) (B.rightFloor c d k)) := by
  constructor
  · rintro _ ⟨y, hy, rfl⟩
    exact H.lower hy
  intro x hx
  have hl := H.left_limit (x := x) (fun y hy ↦ hx ⟨y, hy, rfl⟩)
  rcases le_total (-c) (B.rightFloor c d k) with h | h
  · exact le_min hl (hl.trans h)
  obtain ⟨hr, he⟩ := H.attained h
  exact le_min hl (hx ⟨_, hr, he⟩)

/-- In case of a tie the positive branch really attains the left limit. -/
theorem minimum_at (h : B.rightFloor c d k ≤ -c) : Minimum A B (B.rightVertex d k) := by
  obtain ⟨hr, he⟩ := H.attained h
  refine ⟨hr, fun y hy ↦ ?_⟩
  rw [he, ← min_eq_right h]
  exact H.lower hy

/-- Attainment criterion for the original witness-based interface. -/
theorem minimum_iff : (∃ v, Minimum A B v) ↔ B.rightFloor c d k ≤ -c := by
  refine ⟨?_, fun h ↦ ⟨_, H.minimum_at h⟩⟩
  rintro ⟨y, hy, hmin⟩
  have h := H.left_limit hmin
  rcases le_or_gt y 0 with hn | hp
  · exact False.elim ((H.left_strict hy hn).not_ge h)
  exact (H.right_le hy hp).trans h

end CrossingDrag

/-- Unit mass and unit coefficients. Every box approaching zero from the
left and containing zero fails to admit a minimizing speed. -/
theorem unit_signed_infimum (lo : B.v - B.sv < 0) (hi : 0 ≤ B.v + B.sv)
    (hf : ∀ y ∈ B.speeds, A.drag y / A.mass - 2 * y = Real.sign y - y + y ^ 2) :
    IsGLB ((fun v ↦ A.drag v / A.mass - 2 * v) '' B.speeds) (-1) ∧ ¬ ∃ v, Minimum A B v := by
  have H : CrossingDrag A B 1 1 1 :=
    ⟨lo, hi, one_pos, zero_le_one, one_pos, by simpa using hf⟩
  have h : -1 < B.rightFloor 1 1 1 := by
    unfold Box.rightFloor
    linarith only [sq_nonneg (B.rightVertex 1 1 - 1 / 2)]
  exact ⟨by rw [← min_eq_left h.le]; exact H.isGLB, fun hm ↦ h.not_ge (H.minimum_iff.mp hm)⟩

end SafeAutonomyCBF.EventDriven.Gap
