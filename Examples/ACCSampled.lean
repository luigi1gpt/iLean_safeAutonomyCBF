module

public import Examples.ACCHoldBounds
public import Examples.ACCQP
public import ILeanSafeAutonomyCBF.Feasibility.Recursive
public import ILeanSafeAutonomyCBF.SampledData.IntervalSafety

/-! # Preserving feasibility under sampled ACC control (§4.3)

The test at the update is purely algebraic. Substituting separate worst
cases for resistance, relative speed and distance can be conservative.
The next QP may choose a new force and slack. Existence of future holds
is a separate hypothesis for a nonblocking policy.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.SampledData
open Examples.ACC (gap rel output)

namespace Examples.ACCResistance.Model

@[expose] public noncomputable section

variable (A : Model) (p q : ℝ)

/-- Algebraic reserve for the two hard rows over a constant-force hold.
The rate d need only strictly dominate the magnitude of initial acceleration. -/
structure HoldCheck (x : ℝ × ℝ) (u d Δ : ℝ) : Prop where
  legal : u ∈ A.system.inputs
  rate : |A.acceleration x.1 u| < d
  moving : 0 < x.1 - d * Δ
  safety : u / A.mass ≤ A.resistance (x.1 - d * Δ) / A.mass +
    (p + q) * (A.vp - (x.1 + d * Δ)) + p * q * (A.distanceFloor x d Δ - A.l₀)
  speed : ratio p q * (u / A.mass) ≤
    ratio p q * (A.resistance (x.1 - d * Δ) / A.mass) +
    (ratio p q * (A.vp - (x.1 + d * Δ)) + A.cd * A.gravity)

variable {a b d u : ℝ} {y : ℝ → ℝ × ℝ}

/-- No assumption that the held input satisfies the QP away from the sample. -/
theorem hard_on_hold (hp : 0 < p) (hq : 0 < q)
    (hy : IsSolutionOn (A.system.closedLoop fun _ ↦ u) y (Icc a b))
    (hc : A.HoldCheck p q (y a) u d (b - a)) :
    ∀ t ∈ Icc a b, 0 < (y t).1 ∧ A.Hard p q (y t) u := by
  intro t ht
  obtain ⟨hl, hh, hz⟩ := A.hold_bounds hy hc.rate hc.moving t ht
  have hr := div_le_div_of_nonneg_right (A.resistance_mono hc.moving hl) A.mass_pos.le
  have hw := sub_le_sub_left hh A.vp
  have hk := (ratio_pos hp hq).le
  exact ⟨hc.moving.trans_le hl, hc.legal, hc.safety.trans
    (add_le_add (add_le_add hr (mul_le_mul_of_nonneg_left hw (add_pos hp hq).le))
      (mul_le_mul_of_nonneg_left (sub_le_sub hz le_rfl) (mul_pos hp hq).le)),
    hc.speed.trans (add_le_add (mul_le_mul_of_nonneg_left hr hk)
      (add_le_add (mul_le_mul_of_nonneg_left hw hk) le_rfl))⟩

/-- Time-independent physical domain and the two initial levels of (4.6). -/
def sampleDomain : Set (ℝ × ℝ) :=
  {x | 0 < x.1 ∧ A.l₀ ≤ x.2 ∧ 0 ≤ rel A.vp x + p * gap A.l₀ x}

variable (vd ε w : ℝ) (hw : 0 ≤ w)

/-- Intersample safety and feasibility up to and including the next tick.
Only the force is held. A slack witness can be chosen afresh at each state. -/
theorem safe_hold (hp : 0 < p) (hq : 0 < q) (ha : 0 ≤ a)
    (hy : IsSolutionOn (A.system.closedLoop fun _ ↦ u) y (Icc a b))
    (hc : A.HoldCheck p q (y a) u d (b - a))
    (hx : y a ∈ A.sampleDomain p) (hs : 0 ≤ A.candidate p q (y a)) :
    ∀ t ∈ Icc a b, y t ∈ A.sampleDomain p ∧ 0 ≤ A.candidate p q (y t) ∧
      (A.program p q vd ε w hw (y t)).IsFeasible := by
  have h := A.hard_on_hold p q hp hq hy hc
  have hi : y a ∈ A.system.hocbfRegion (output A.l₀) (gains p q) 2 a :=
    (A.region_iff _ _ _).mpr ⟨sub_nonneg.mpr hx.2.1, hx.2.2⟩
  have hreg := (A.chain p q hp hq).mem_on ha hy hi
    (fun i hii _ _ ↦ gains_sign p q hp hq i hii _)
    (fun t ht _ ↦ (A.acceleration_iff p q t (h t ht).1 u).mpr (h t ht).2.2.1)
  have hcap := hy.safe_of_cbf (A.candidate_smooth p q) (α := id) (fun _ hn ↦ hn.le) hs
    (fun t ht ↦ (A.candidate_row p q (h t ht).1 u).mpr (h t ht).2.2.2)
  intro t ht
  obtain ⟨hb, hψ⟩ := (A.region_iff _ _ t).mp (hreg t ht)
  exact ⟨⟨(h t ht).1, sub_nonneg.mp hb, hψ⟩, hcap t ht,
    (PointProblem.isFeasible_iff _).mpr ⟨u, (h t ht).2⟩⟩

/-- Sampling relation for a force selection predicate, such as membership
in the QP argmin. Only true positive-speed solutions are included. -/
def holdStep (select : ℝ × ℝ → ℝ → Prop) (Δ : ℝ) (x z : ℝ × ℝ) : Prop :=
  0 < Δ ∧ ∃ u ∈ A.system.inputs, select x u ∧ ∃ r : ℝ → ℝ × ℝ,
    r 0 = x ∧ r Δ = z ∧ IsSolutionOn (A.system.closedLoop fun _ ↦ u) r (Icc 0 Δ) ∧
    ∀ t ∈ Icc 0 Δ, 0 < (r t).1

variable {sel : ℝ × ℝ → ℝ → Prop} {Δ : ℝ}

/-- Definition 4.1 including nonblocking on a specified operating domain.
The reserve must pass for every permitted force at each qualified state.
To iterate within a smaller domain one must also show that it is preserved. -/
theorem recursive_of_check (hp : 0 < p) (hq : 0 < q)
    {X : Set (ℝ × ℝ)} (hX : X ⊆ A.sampleDomain p)
    (hlive : ∀ x ∈ X, (A.program p q vd ε w hw x).IsFeasible →
      0 ≤ A.candidate p q x → ∃ z, A.holdStep sel Δ x z)
    (hcheck : ∀ x ∈ X, (A.program p q vd ε w hw x).IsFeasible →
      0 ≤ A.candidate p q x → ∀ f ∈ A.system.inputs, sel x f → ∃ c, A.HoldCheck p q x f c Δ) :
    IsFeasibilityConstraintOn X (fun x ↦ (A.program p q vd ε w hw x).IsFeasible)
      (A.holdStep sel Δ) (A.candidate p q) := by
  intro x hx hf hs
  refine ⟨hlive x hx hf hs, ?_⟩
  rintro _ ⟨hΔ, f, hu, hsel, r, rfl, rfl, hr, _⟩
  obtain ⟨c, hc⟩ := hcheck _ hx hf hs f hu hsel
  exact (A.safe_hold p q vd ε w hw hp hq le_rfl hr (d := c)
    (by rwa [sub_zero]) (hX hx) hs Δ (right_mem_Icc.mpr hΔ.le)).2.2

/-- Iterate over any finite prefix of joined holds. The check at tick n
is conditional on feasibility there. At the final tick no new force or
new solution needs to have been selected. -/
theorem checked_prefix (hp : 0 < p) (hq : 0 < q)
    {τ : Schedule} {N : ℕ} {r : ℕ → ℝ → ℝ × ℝ} {f : ℕ → ℝ}
    (ha : 0 ≤ τ.tick 0)
    (hsol : ∀ i ≤ N, IsSolutionOn (A.system.closedLoop fun _ ↦ f i)
      (r i) (Icc (τ.tick i) (τ.tick (i + 1))))
    (hj : ∀ i ≤ N, r i (τ.tick (i + 1)) = r (i + 1) (τ.tick (i + 1)))
    (hi : r 0 (τ.tick 0) ∈ A.sampleDomain p)
    (hs : 0 ≤ A.candidate p q (r 0 (τ.tick 0)))
    (hf : (A.program p q vd ε w hw (r 0 (τ.tick 0))).IsFeasible)
    (hcheck : ∀ i ≤ N, r i (τ.tick i) ∈ A.sampleDomain p →
      0 ≤ A.candidate p q (r i (τ.tick i)) →
      (A.program p q vd ε w hw (r i (τ.tick i))).IsFeasible →
      ∃ c, A.HoldCheck p q (r i (τ.tick i)) (f i) c (τ.tick (i + 1) - τ.tick i)) :
    ∀ t ∈ Icc (τ.tick 0) (τ.tick (N + 1)), τ.stitch r t ∈ A.sampleDomain p ∧
      0 ≤ A.candidate p q (τ.stitch r t) ∧ (A.program p q vd ε w hw (τ.stitch r t)).IsFeasible := by
  refine safe_prefix (C := {x | x ∈ A.sampleDomain p ∧ 0 ≤ A.candidate p q x ∧
    (A.program p q vd ε w hw x).IsFeasible}) ⟨hi, hs, hf⟩ hj ?_
  rintro i h ⟨hx, hs', hf'⟩
  obtain ⟨_, hc⟩ := hcheck i h hx hs' hf'
  exact A.safe_hold p q vd ε w hw hp hq (ha.trans (τ.strict.monotone (Nat.zero_le i)))
    (hsol i h) hc hx hs'

end
end Examples.ACCResistance.Model
