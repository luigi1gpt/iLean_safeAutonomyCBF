module

public import Examples.ACCComparison
public import ILeanSafeAutonomyCBF.CBF.Restricted
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Example 4.4: when the two auxiliary levels admit CBF certificates

The best derivative depends on speed alone. On a domain containing all
distances for each allowed speed, testing it at level zero is both necessary
and sufficient. The common control below is also valid for the original row.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Examples.ACC (gap rel output)

namespace Examples.ACCResistance.Model

@[expose] public noncomputable section

variable (A : Model) (p q : ℝ) {x : ℝ × ℝ} {V : Set ℝ} {α β γ : ℝ → ℝ}

/-- Maximum derivative of the normalized level at a positive speed. -/
def reserve (v : ℝ) := A.resistance v / A.mass + A.candidate p q (v, 0)

theorem normalized_max (hv : 0 < x.1) :
    A.system.cbfValue (A.normalized p q) α x A.lower =
      A.reserve p q x.1 + α (A.normalized p q x) ∧
    ∀ u ∈ A.system.inputs, A.system.cbfValue (A.normalized p q) α x u ≤
      A.reserve p q x.1 + α (A.normalized p q x) := by
  have eq (u : ℝ) : A.system.cbfValue (A.normalized p q) α x u =
      A.resistance x.1 / A.mass + ratio p q * rel A.vp x - u / A.mass +
        α (A.normalized p q x) := by
    have h := A.normalized_value p q hv 0 u
    simp only [cbfValue, zero_mul, add_zero] at h
    exact congrArg (· + α (A.normalized p q x)) h
  have hl : A.lower / A.mass = -A.cd * A.gravity := by
    rw [div_eq_iff A.mass_pos.ne', lower, mul_right_comm]
  simp only [eq, hl, reserve, candidate, rel]
  constructor
  · ring
  · intro u hu
    linarith only [((A.force_iff u).mp hu).1]

theorem reduced_max (hp : 0 < p) (hq : 0 < q) (hv : 0 < x.1) :
    A.system.cbfValue (A.reduced p q) β x A.lower =
      (p + q) * A.reserve p q x.1 + β (A.reduced p q x) ∧
    ∀ u ∈ A.system.inputs, A.system.cbfValue (A.reduced p q) β x u ≤
      (p + q) * A.reserve p q x.1 + β (A.reduced p q x) := by
  have eq (u : ℝ) : A.system.cbfValue (A.reduced p q) β x u =
      (p + q) * A.system.cbfValue (A.normalized p q) (fun _ ↦ 0) x u +
        β (A.reduced p q x) := by
    have h := A.reduced_value p q hp hq x 0 u
    simp only [cbfValue, zero_mul, add_zero] at h ⊢
    rw [h]
  have hm := A.normalized_max p q (α := fun _ ↦ 0) hv
  simp only [add_zero] at hm
  simp only [eq]
  exact ⟨by rw [hm.1], fun u hu ↦ add_le_add_left
    (mul_le_mul_of_nonneg_left (hm.2 u hu) (add_pos hp hq).le) _⟩

private theorem gain_nonneg {b : ℝ × ℝ → ℝ} (hk : IsClassKFor α b) (hx : 0 ≤ b x) :
    0 ≤ α (b x) := by
  rcases hk with ⟨_, h, ha⟩ | h
  · exact h.mapsTo ⟨hx, ha x hx⟩
  · exact h.zero ▸ h.increasing.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx

/-- A single physical force realizes both tests, with independent gains. -/
theorem auxiliary_braking (hp : 0 < p) (hq : 0 < q) (hv : 0 < x.1)
    (hk : IsClassKFor α (A.normalized p q)) (hj : IsClassKFor β (A.reduced p q))
    (hr : 0 ≤ A.reserve p q x.1) (hb : 0 ≤ A.reduced p q x) :
    A.lower ∈ A.system.safeInputs (A.normalized p q) α x ∩
      A.system.safeInputs (A.reduced p q) β x := by
  have hl := (A.corner p q).1
  refine ⟨⟨hl, ?_⟩, hl, ?_⟩
  · rw [(A.normalized_max p q hv).1]
    exact add_nonneg hr (gain_nonneg hk ((A.normalized_nonneg_iff p q hp hq).mpr hb))
  · rw [(A.reduced_max p q hp hq hv).1]
    exact add_nonneg (mul_nonneg (add_pos hp hq).le hr) (gain_nonneg hj hb)

/-- Any subset on which the best derivative is nonnegative suffices.
This is stronger than a boundary test when distances are restricted. -/
theorem restricted {X : Set (ℝ × ℝ)} (hp : 0 < p) (hq : 0 < q)
    (hk : IsClassKFor α (A.normalized p q)) (hj : IsClassKFor β (A.reduced p q))
    (hv : ∀ z ∈ X, 0 < z.1) (hr : ∀ z ∈ X, 0 ≤ A.reduced p q z → 0 ≤ A.reserve p q z.1) :
    A.system.IsCBFWithOn (A.normalized p q) α X ∧
      A.system.IsCBFWithOn (A.reduced p q) β X := by
  have hs : ContDiff ℝ 1 (A.reduced p q) := by
    unfold reduced rel gap
    exact ((contDiff_const.mul (contDiff_const.sub contDiff_fst)).add
      (contDiff_const.mul (contDiff_snd.sub contDiff_const))).add contDiff_const
  have h (z) (hz : z ∈ X) (hb : 0 ≤ A.reduced p q z) :=
    A.auxiliary_braking p q hp hq (hv z hz) hk hj (hr z hz hb) hb
  constructor
  · refine .of_witness (A.normalized_smooth p q) hk (fun z _ _ ↦ ?_) ?_
    · exact (hasRelativeDegreeOn_one_iff.mp (A.normalized_degree p q)).2.2 z (mem_univ z)
    · intro z hz hb
      exact ⟨A.lower, (h z hz ((A.normalized_nonneg_iff p q hp hq).mp hb)).1⟩
  · refine .of_witness hs hj (fun z _ _ ↦ ?_) ?_
    · exact (hasRelativeDegreeOn_one_iff.mp (A.reduced_degree p q hp hq)).2.2 z (mem_univ z)
    · exact fun z hz hb ↦ ⟨A.lower, (h z hz hb).2⟩

/-- For each permitted speed the cylinder contains a zero of both levels.
Thus even one certificate forces the gain-independent speed test. -/
theorem restricted_iff (hp : 0 < p) (hq : 0 < q)
    (hk : IsClassKFor α (A.normalized p q)) (hj : IsClassKFor β (A.reduced p q))
    (hv : ∀ v ∈ V, 0 < v) :
    (A.system.IsCBFWithOn (A.normalized p q) α {z | z.1 ∈ V} ↔
      ∀ v ∈ V, 0 ≤ A.reserve p q v) ∧
    (A.system.IsCBFWithOn (A.reduced p q) β {z | z.1 ∈ V} ↔
      ∀ v ∈ V, 0 ≤ A.reserve p q v) := by
  have boundary (v : ℝ) : ∃ z : ℝ × ℝ, z.1 = v ∧
      A.reduced p q z = 0 ∧ A.normalized p q z = 0 := by
    let z := (v, A.l₀ - ((p + q) * (A.vp - v) + A.cd * A.gravity) / (p * q))
    have h : A.reduced p q z = 0 := by
      dsimp [z, reduced, rel, gap]
      field_simp
      ring
    exact ⟨z, rfl, h, (mul_eq_zero.mp ((A.normalized_scaled p q hp hq z).trans h)).resolve_left
      (add_pos hp hq).ne'⟩
  have suff (hr : ∀ v ∈ V, 0 ≤ A.reserve p q v) :=
    A.restricted p q (X := {z | z.1 ∈ V}) hp hq hk hj
      (fun z hz ↦ hv z.1 hz) (fun z hz _ ↦ hr z.1 hz)
  refine ⟨⟨?_, fun h ↦ (suff h).1⟩, ⟨?_, fun h ↦ (suff h).2⟩⟩
  · intro h v hV
    obtain ⟨z, rfl, _, hl⟩ := boundary v
    apply h.boundary_bound hV hl
    simpa only [add_zero] using (A.normalized_max p q (α := fun _ ↦ 0) (x := z) (hv _ hV)).2
  · intro h v hV
    obtain ⟨z, rfl, hb, _⟩ := boundary v
    apply (mul_nonneg_iff_of_pos_left (add_pos hp hq)).mp
    apply h.boundary_bound hV hb
    simpa only [add_zero] using (A.reduced_max p q hp hq (β := fun _ ↦ 0) (x := z) (hv _ hV)).2

/-- The book's cap is sufficient for a strictly positive reserve. -/
theorem reserve_pos (hp : 0 < p) (hq : 0 < q) (hv : 0 < x.1) (hs : x.1 ≤ A.speedLimit p q) :
    0 < A.reserve p q x.1 :=
  add_pos_of_pos_of_nonneg (div_pos (A.resistance_pos hv) A.mass_pos)
    ((A.speed_iff p q hp hq (x := x)).mpr hs)

/-- Both restricted certificates hold on the entire speed strip (4.35),
including its upper endpoint and with no restriction on the distance. -/
theorem speed_certificates (hp : 0 < p) (hq : 0 < q)
    (hk : IsClassKFor α (A.normalized p q)) (hj : IsClassKFor β (A.reduced p q)) :
    A.system.IsCBFWithOn (A.normalized p q) α {z | z.1 ∈ Ioc 0 (A.speedLimit p q)} ∧
    A.system.IsCBFWithOn (A.reduced p q) β {z | z.1 ∈ Ioc 0 (A.speedLimit p q)} :=
  A.restricted p q hp hq hk hj (fun _ hz ↦ hz.1)
    (fun z hz _ ↦ (A.reserve_pos p q hp hq (x := z) hz.1 hz.2).le)

/-- The same braking force works for the original, candidate and both
auxiliary rows. The two auxiliary gains need not be matched or linear. -/
theorem common_braking (hp : 0 < p) (hq : 0 < q) (hv : 0 < x.1)
    (hs : x.1 ≤ A.speedLimit p q) (hb : 0 ≤ A.reduced p q x)
    (hk : IsClassKFor α (A.normalized p q)) (hj : IsClassKFor β (A.reduced p q))
    (hu : ClassKOn γ (Ici 0)) (t : ℝ) :
    A.lower ∈ A.system.hocbfInputs (output A.l₀) (gains p q) 2 (t, x) ∩
      A.system.safeInputs (A.candidate p q) γ x ∧
    A.lower ∈ A.system.safeInputs (A.normalized p q) α x ∩
      A.system.safeInputs (A.reduced p q) β x := by
  have hi := hb.trans (A.reduced_lt_margin p q hv).le
  rw [A.margin_eq p q hv] at hi
  exact ⟨((A.comparison p q hp hq).corner_mem hv hi ((A.speed_iff p q hp hq).mpr hs) hu t).1,
    A.auxiliary_braking p q hp hq hv hk hj (A.reserve_pos p q hp hq hv hs).le hb⟩

end
end Examples.ACCResistance.Model
