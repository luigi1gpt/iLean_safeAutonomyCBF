module

public import Examples.ACCCandidate
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Example 4.4: exactly what the speed cap can guarantee

We compare a normalized sufficient level with the maximum over the
force interval. All statements about the original vehicle use positive
speed. No global feasibility assumption on the high-order set is used.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Examples.ACC (gap rel output)

namespace Examples.ACCResistance.Model

@[expose] public noncomputable section

variable (A : Model) (p q : ℝ) {x : ℝ × ℝ}

theorem candidate_rate (hp : 0 < p) (hq : 0 < q) (hv : 0 < x.1) :
    0 < A.system.lieF (A.candidate p q) x ∧
    0 ≤ A.system.lieF (A.candidate p q) x + A.system.lieG (A.candidate p q) x A.lower := by
  have hf : 0 < A.system.lieF (A.candidate p q) x := by
    rw [A.candidate_drift p q hv]
    exact mul_pos (ratio_pos hp hq) (div_pos (A.resistance_pos hv) A.mass_pos)
  refine ⟨hf, add_nonneg hf.le ?_⟩
  rw [A.candidate_parallel, A.lieF_gap, smul_apply, A.lieG_rel, smul_eq_mul]
  have hl : A.lower ≤ 0 := by
    unfold lower
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr A.cd_pos.le) A.mass_pos.le) A.gravity_pos.le
  exact mul_nonneg (ratio_pos hp hq).le (neg_nonneg.mpr
    (div_nonpos_of_nonpos_of_nonneg hl A.mass_pos.le))

theorem comparison (hp : 0 < p) (hq : 0 < q) :
    A.system.HighFeasibilityComparison (gap A.l₀) (gains p q) 1 A.lower
      {z | 0 < z.1} (A.normalized p q) (A.candidate p q) (p + q) := by
  refine ⟨⟨(A.corner p q).1, fun z _ ↦ (A.corner p q).2 z (mem_univ z)⟩,
    add_pos hp hq, ?_, ?_, fun _ hz ↦ (A.candidate_rate p q hp hq hz).2⟩
  · intro z hz
    rw [A.normalized_scaled p q hp hq, ← A.margin_eq p q (x := z) hz]
    exact (A.reduced_lt_margin p q hz).le
  · intro z hz u
    rw [← hocbfValue_eq_cbfValue_last _ _ _ _ 0]
    exact A.normalized_row p q hp hq hz 0 u

/-- Sharp pointwise gap threshold for the original HOCBF row. -/
theorem gap_iff (hp : 0 < p) (hq : 0 < q) (hv : 0 < x.1) (t : ℝ) :
    (A.system.hocbfInputs (output A.l₀) (gains p q) 2 (t, x)).Nonempty ↔
      ((p + q) * (x.1 - A.vp) - A.cd * A.gravity - A.resistance x.1 / A.mass) / (p * q)
        ≤ gap A.l₀ x := by
  rw [← A.margin_iff p q t hv, div_le_iff₀ (mul_pos hp hq)]
  unfold margin cap rel
  constructor <;> intro hh <;> linarith only [hh]

/-- At a fixed gap this is the least threshold guaranteeing (4.30)
uniformly over all positive ego speeds allowed by (4.35). -/
def uniformGap :=
  A.cd * A.gravity * ((p + q) ^ 2 - p * q) / (p * q) ^ 2

theorem uniformGap_iff (hp : 0 < p) (hq : 0 < q) (z : ℝ) :
    A.uniformGap p q ≤ z - A.l₀ ↔
      ∀ v : ℝ, 0 < v → v ≤ A.speedLimit p q → 0 ≤ A.reduced p q (v, z) := by
  have hmax : 0 < A.speedLimit p q := add_pos_of_nonneg_of_pos A.lead_nonneg
    (div_pos (mul_pos (mul_pos A.cd_pos A.gravity_pos) (add_pos hp hq)) (mul_pos hp hq))
  have he : A.reduced p q (A.speedLimit p q, z) = p * q * (z - A.l₀ - A.uniformGap p q) := by
    dsimp [reduced, gap, rel, uniformGap, speedLimit]
    field_simp
    ring
  rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_left (mul_pos hp hq), ← he]
  constructor
  · intro h v _ hv
    refine h.trans ?_
    dsimp [reduced, gap, rel]
    exact add_le_add_left (add_le_add_left
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hv _) (add_pos hp hq).le) _) _
  · exact fun h ↦ h _ hmax le_rfl

variable {αu : ℝ → ℝ}

/-- (4.35) lets us add the candidate and normalized rows without losing
feasibility at a state where the original high-order row is possible. -/
theorem joint_iff (hp : 0 < p) (hq : 0 < q) (hv : 0 < x.1) (hs : x.1 ≤ A.speedLimit p q)
    (hu : ClassKOn αu (Ici 0)) (t : ℝ) :
    0 ≤ A.margin p q x ↔
      ∃ u ∈ A.system.hocbfInputs (output A.l₀) (gains p q) 2 (t, x) ∩
        A.system.safeInputs (A.candidate p q) αu x,
        u ∈ A.system.safeInputs (A.normalized p q) (fun s ↦ (p + q) * s) x := by
  rw [A.margin_eq p q hv]
  exact (A.comparison p q hp hq).common_iff hv ((A.speed_iff p q hp hq).mpr hs) hu t

variable {k : ℝ × ℝ × ℝ → ℝ} {y : ℝ → ℝ × ℝ} {T : ℝ}

/-- Theorem 4.4 with the conservative level. Merely executing (4.31)
yields a feasible set at every time, not safety of that execution. -/
theorem available (hp : 0 < p) (hq : 0 < q)
    (hy : IsSolutionOn (A.system.closedLoop k) y (Icc 0 T)) (hv : ∀ t ∈ Icc 0 T, 0 < (y t).1)
    (hi : 0 ≤ A.reduced p q (y 0)) {c : ℝ} (hc : 0 < c)
    (hr : ∀ t ∈ Icc 0 T,
      0 ≤ A.system.cbfValue (A.reduced p q) (fun s ↦ c * s) (y t) (k (t, y t))) :
    ∀ t ∈ Icc 0 T,
      (A.system.hocbfInputs (output A.l₀) (gains p q) 2 (t, y t)).Nonempty := by
  have h := A.comparison p q hp hq
  refine hocbfInputs_nonempty_on_of_lower_bound h.corner h.pos.le h.lower hy hv
    ((A.normalized_nonneg_iff p q hp hq).mpr hi) (A.normalized_smooth p q)
    (β := fun s ↦ c * s) (fun _ hh ↦ mul_nonpos_of_nonneg_of_nonpos hc.le hh.le) ?_
  intro t ht
  have hh := hr t ht
  rwa [A.reduced_value p q hp hq, mul_nonneg_iff_of_pos_left h.pos] at hh

/-- Negative-argument condition for the two positive linear gains. -/
theorem gains_sign (hp : 0 < p) (hq : 0 < q) (i : ℕ) (_ : i < 2) (s : ℝ) (hs : s < 0) :
    gains p q i s ≤ 0 := by
  change (if i = 0 then p else q) * s ≤ 0
  exact mul_nonpos_of_nonneg_of_nonpos (by split <;> positivity) hs.le

/-- Common execution preserves both levels, the speed cap and safety. -/
theorem safe_on (hp : 0 < p) (hq : 0 < q)
    (hy : IsSolutionOn (A.system.closedLoop k) y (Icc 0 T)) (hv : ∀ t ∈ Icc 0 T, 0 < (y t).1)
    (h₀ : y 0 ∈ A.system.hocbfRegion (output A.l₀) (gains p q) 2 0)
    (hi : 0 ≤ A.reduced p q (y 0)) (hs : (y 0).1 ≤ A.speedLimit p q)
    (hn : ∀ r : ℝ, r < 0 → αu r ≤ 0)
    (hr : ∀ t ∈ Icc 0 T,
      k (t, y t) ∈ A.system.hocbfInputs (output A.l₀) (gains p q) 2 (t, y t) ∩
        A.system.safeInputs (A.candidate p q) αu (y t)) :
    ∀ t ∈ Icc 0 T, (y t).1 ≤ A.speedLimit p q ∧ 0 ≤ A.reduced p q (y t) ∧
      y t ∈ A.system.hocbfRegion (output A.l₀) (gains p q) 2 t ∧ A.l₀ ≤ (y t).2 := by
  have h := (A.comparison p q hp hq).preserve hy hv ((A.normalized_nonneg_iff p q hp hq).mpr hi)
    ((A.speed_iff p q hp hq).mpr hs) (A.normalized_smooth p q) (A.candidate_smooth p q) hn hr
  have hb := (A.chain p q hp hq).region_and_output_on hy h₀ (gains_sign p q hp hq)
    (fun t ht ↦ (hr t ht).1)
  intro t ht
  exact ⟨(A.speed_iff p q hp hq).mp (h t ht).1,
    (A.normalized_nonneg_iff p q hp hq).mp (h t ht).2.1, (hb t ht).1, sub_nonneg.mp (hb t ht).2⟩

/-- Constructive repair of Theorem 4.5 on any positive-speed segment of
maximum braking. Neither input feasibility nor safety is assumed on it. -/
theorem braking_on (hp : 0 < p) (hq : 0 < q)
    (hy : IsSolutionOn (A.system.closedLoop fun _ ↦ A.lower) y (Icc 0 T))
    (hv : ∀ t ∈ Icc 0 T, 0 < (y t).1)
    (h₀ : y 0 ∈ A.system.hocbfRegion (output A.l₀) (gains p q) 2 0)
    (hi : 0 ≤ A.reduced p q (y 0)) (hs : (y 0).1 ≤ A.speedLimit p q)
    (hu : ClassKOn αu (Ici 0)) :
    ∀ t ∈ Icc 0 T,
      A.lower ∈ A.system.hocbfInputs (output A.l₀) (gains p q) 2 (t, y t) ∩
        A.system.safeInputs (A.candidate p q) αu (y t) ∧
      A.lower ∈ A.system.safeInputs (A.normalized p q) (fun s ↦ (p + q) * s) (y t) ∧
      (y t).1 ≤ A.speedLimit p q ∧ 0 ≤ A.reduced p q (y t) ∧ A.l₀ ≤ (y t).2 := by
  have h := (A.comparison p q hp hq).corner_solution hy hv
    ((A.normalized_nonneg_iff p q hp hq).mpr hi) ((A.speed_iff p q hp hq).mpr hs)
    (fun _ _ ↦ (A.normalized_smooth p q).differentiable_one _)
    (fun _ _ ↦ (A.candidate_smooth p q).differentiable_one _) hu
  have hb := (A.chain p q hp hq).region_and_output_on hy h₀ (gains_sign p q hp hq)
    (fun t ht ↦ (h t ht).2.2.1.1)
  intro t ht
  exact ⟨(h t ht).2.2.1, (h t ht).2.2.2, (A.speed_iff p q hp hq).mp (h t ht).1,
    (A.normalized_nonneg_iff p q hp hq).mp (h t ht).2.1, sub_nonneg.mp (hb t ht).2⟩

open scoped Topology in
/-- At every positive initial speed, Picard–Lindelöf gives a braking solution.
Shrink the time interval by continuity to stay on the physical branch. -/
theorem local_braking_solution (hv : 0 < x.1) :
    ∃ T > (0 : ℝ), ∃ y : ℝ → ℝ × ℝ, y 0 = x ∧
      IsSolutionOn (A.system.closedLoop fun _ ↦ A.lower) y (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, 0 < (y t).1 := by
  let F := fun z ↦ A.system.f z + A.system.g z A.lower
  have hf : ContDiffAt ℝ 1 F x := by
    unfold F system
    dsimp only
    unfold movingResistance rel
    simp only [div_eq_mul_inv]
    fun_prop
  obtain ⟨y, hy, ε, hε, hd⟩ :=
    hf.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have h₀ : (0 : ℝ) ∈ Ioo (0 - ε) (0 + ε) := by simp [hε]
  have hpos : {t | 0 < (y t).1} ∈ 𝓝 0 :=
    (hd 0 h₀).continuousAt.fst (Ioi_mem_nhds (show 0 < (y 0).1 by rwa [hy]))
  obtain ⟨T, hT, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (mem_nhdsWithin_of_mem_nhds (Filter.inter_mem (Ioo_mem_nhds h₀.1 h₀.2) hpos))
  exact ⟨T, hT, y, hy, fun t ht ↦ (hd t (hsub ht).1).hasDerivWithinAt,
    fun _ ht ↦ (hsub ht).2⟩

/-- The initial conditions of Example 4.4 suffice for a nontrivial safe
braking segment. The existence time may depend on the initial state. -/
theorem local_braking (hp : 0 < p) (hq : 0 < q) (hv : 0 < x.1)
    (h₀ : x ∈ A.system.hocbfRegion (output A.l₀) (gains p q) 2 0)
    (hi : 0 ≤ A.reduced p q x) (hs : x.1 ≤ A.speedLimit p q)
    (hu : ClassKOn αu (Ici 0)) :
    ∃ T > (0 : ℝ), ∃ y : ℝ → ℝ × ℝ, y 0 = x ∧
      IsSolutionOn (A.system.closedLoop fun _ ↦ A.lower) y (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, 0 < (y t).1 ∧
        A.lower ∈ A.system.hocbfInputs (output A.l₀) (gains p q) 2 (t, y t) ∩
          A.system.safeInputs (A.candidate p q) αu (y t) ∧
        A.lower ∈ A.system.safeInputs (A.normalized p q) (fun s ↦ (p + q) * s) (y t) ∧
        (y t).1 ≤ A.speedLimit p q ∧ 0 ≤ A.reduced p q (y t) ∧ A.l₀ ≤ (y t).2 := by
  obtain ⟨T, hT, y, he, hy, hpos⟩ := A.local_braking_solution hv
  rw [← he] at h₀ hi hs
  exact ⟨T, hT, y, he, hy, fun t ht ↦
    ⟨hpos t ht, A.braking_on p q hp hq hy hpos h₀ hi hs hu t ht⟩⟩

end

end Examples.ACCResistance.Model
