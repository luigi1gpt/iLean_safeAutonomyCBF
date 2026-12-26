module

public import ILeanSafeAutonomyCBF.Adaptive.RelaxationGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-! # Joint feasibility throughout a hold in §6.3.3

Fix the physical command before choosing a constant auxiliary acceleration.
Physical paths may vary with the disturbance but not with that acceleration.
The force test includes every time on the closed segment.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.RACBF.Gap

/-- Coefficient of a constant auxiliary acceleration after time t. -/
def response (j l t : ℝ) := 1 + (j + l) * t + j * l * t ^ 2 / 2

def lowerAt (j l ra r q t : ℝ) := -aux j l ra (r + q * t) q 0 / response j l t

def upperAt (k h ρ σ r q b s a t : ℝ) :=
  main k h ρ σ b s (r + q * t) q a 0 / response k h t

theorem response_pos {j l t : ℝ} (hj : 0 ≤ j) (hl : 0 ≤ l) (ht : 0 ≤ t) :
    0 < response j l t := by
  unfold response
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (add_nonneg hj hl) ht))
    (div_nonneg (mul_nonneg (mul_nonneg hj hl) (sq_nonneg _)) zero_le_two)

theorem aux_hold_iff {j l t : ℝ} (hj : 0 ≤ j) (hl : 0 ≤ l) (ht : 0 ≤ t)
    (ra r q ν : ℝ) :
    0 ≤ aux j l ra (r + q * t + ν / 2 * t ^ 2) (q + ν * t) ν ↔
      lowerAt j l ra r q t ≤ ν := by
  rw [lowerAt, div_le_iff₀ (response_pos hj hl ht)]
  unfold aux response
  constructor <;> intro hz <;> linarith only [hz]

theorem main_hold_iff {k h t : ℝ} (hk : 0 ≤ k) (hh : 0 ≤ h) (ht : 0 ≤ t)
    (ρ σ r q b s a ν : ℝ) :
    0 ≤ main k h ρ σ b s (r + q * t + ν / 2 * t ^ 2) (q + ν * t) a ν ↔
      ν ≤ upperAt k h ρ σ r q b s a t := by
  rw [upperAt, le_div_iff₀ (response_pos hk hh ht)]
  unfold main response
  constructor <;> intro hz <;> linarith only [hz]

theorem lowerAt_mono {j l ra r t d : ℝ} (hj : 0 ≤ j) (hl : 0 ≤ l)
    (hr : ra ≤ r) (ht : 0 ≤ t) (hd : t ≤ d) :
    lowerAt j l ra r 0 t ≤ lowerAt j l ra r 0 d := by
  have hm : response j l t ≤ response j l d :=
    add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd (add_nonneg hj hl)))
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ht hd 2) (mul_nonneg hj hl)) zero_le_two)
  simp only [lowerAt, aux, zero_mul, add_zero, mul_zero, zero_add, neg_div]
  exact neg_le_neg (div_le_div_of_nonneg_left
    (mul_nonneg (mul_nonneg hj hl) (sub_nonneg.mpr hr)) (response_pos hj hl ht) hm)

/-- At rest above the reserve, the endpoint is the tightest auxiliary test. -/
theorem aux_on_iff {j l ra r d : ℝ} (hj : 0 ≤ j) (hl : 0 ≤ l) (hr : ra ≤ r)
    (hd : 0 ≤ d) (ν : ℝ) :
    (∀ t ∈ Icc 0 d, 0 ≤ aux j l ra (r + ν / 2 * t ^ 2) (ν * t) ν) ↔
      lowerAt j l ra r 0 d ≤ ν := by
  have he (t : ℝ) (ht : 0 ≤ t) :
      0 ≤ aux j l ra (r + ν / 2 * t ^ 2) (ν * t) ν ↔ lowerAt j l ra r 0 t ≤ ν := by
    simpa only [zero_mul, zero_add, add_zero] using aux_hold_iff hj hl ht ra r 0 ν
  exact ⟨fun H ↦ (he d hd).mp (H d (right_mem_Icc.mpr hd)),
    fun H t ht ↦ (he t ht.1).mpr ((lowerAt_mono hj hl hr ht.1 ht.2).trans H)⟩

variable {ι : Type*} {k h j l d : ℝ} (ra ρ σ r q : ℝ)
  (legal : ℝ → Prop) (b s a : ι → ℝ → ℝ)

/-- All physical paths use the same two commands, chosen before the path. -/
def JointHold (k h j l d ra ρ σ r q : ℝ) (legal : ℝ → Prop) (b s a : ι → ℝ → ℝ)
    (ν : ℝ) : Prop :=
  ∀ t ∈ Icc 0 d, legal t ∧
    0 ≤ aux j l ra (r + q * t + ν / 2 * t ^ 2) (q + ν * t) ν ∧
    ∀ i, 0 ≤ main k h ρ σ (b i t) (s i t)
      (r + q * t + ν / 2 * t ^ 2) (q + ν * t) (a i t) ν

theorem jointHold_iff (hk : 0 ≤ k) (hh : 0 ≤ h) (hj : 0 ≤ j) (hl : 0 ≤ l) (ν : ℝ) :
    JointHold k h j l d ra ρ σ r q legal b s a ν ↔
      ∀ t ∈ Icc 0 d, legal t ∧ lowerAt j l ra r q t ≤ ν ∧
        ∀ i, ν ≤ upperAt k h ρ σ r q (b i t) (s i t) (a i t) t := by
  unfold JointHold
  refine forall_congr' fun t ↦ forall_congr' fun ht ↦ ?_
  exact and_congr_right' (and_congr (aux_hold_iff hj hl ht.1 ra r q ν)
    (forall_congr' fun i ↦ main_hold_iff hk hh ht.1 ρ σ r q (b i t) (s i t) (a i t) ν))

/-- Cross-time comparison eliminates the shared input. Checking just the
two bounds at the same time would permit different inputs at each time. -/
theorem exists_jointHold_iff [Nonempty ι] (hk : 0 ≤ k) (hh : 0 ≤ h)
    (hj : 0 ≤ j) (hl : 0 ≤ l) (hd : 0 ≤ d) :
    (∃ ν, JointHold k h j l d ra ρ σ r q legal b s a ν) ↔
      (∀ t ∈ Icc 0 d, legal t) ∧ ∀ t ∈ Icc 0 d, ∀ τ ∈ Icc 0 d, ∀ i,
        lowerAt j l ra r q t ≤ upperAt k h ρ σ r q (b i τ) (s i τ) (a i τ) τ := by
  have he := jointHold_iff (d := d) ra ρ σ r q legal b s a hk hh hj hl
  constructor
  · rintro ⟨ν, hν⟩
    have H := (he ν).mp hν
    exact ⟨fun t ht ↦ (H t ht).1, fun t ht τ hτ i ↦
      (H t ht).2.1.trans ((H τ hτ).2.2 i)⟩
  · rintro ⟨hu, hbounds⟩
    let L := lowerAt j l ra r q '' Icc 0 d
    have h₀ := left_mem_Icc.mpr hd
    have hn : L.Nonempty := ⟨_, 0, h₀, rfl⟩
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hb : BddAbove L := by
      refine ⟨upperAt k h ρ σ r q (b i 0) (s i 0) (a i 0) 0, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      exact hbounds t ht 0 h₀ i
    refine ⟨sSup L, (he _).mpr fun t ht ↦
      ⟨hu t ht, le_csSup hb ⟨t, ht, rfl⟩, fun x ↦ csSup_le hn ?_⟩⟩
    rintro _ ⟨τ, hτ, rfl⟩
    exact hbounds τ hτ t ht x

/-- With zero initial auxiliary velocity the terminal auxiliary floor is
a canonical common choice whenever any constant choice works. -/
theorem jointHold_rest_iff (hk : 0 ≤ k) (hh : 0 ≤ h) (hj : 0 ≤ j) (hl : 0 ≤ l)
    (hr : ra ≤ r) (hd : 0 ≤ d) :
    (∃ ν, JointHold k h j l d ra ρ σ r 0 legal b s a ν) ↔
      JointHold k h j l d ra ρ σ r 0 legal b s a (lowerAt j l ra r 0 d) := by
  have he := jointHold_iff (d := d) ra ρ σ r 0 legal b s a hk hh hj hl
  constructor
  · rintro ⟨ν, hν⟩
    have H := (he ν).mp hν
    refine (he _).mpr fun t ht ↦ ⟨(H t ht).1, lowerAt_mono hj hl hr ht.1 ht.2, fun i ↦ ?_⟩
    exact (H d (right_mem_Icc.mpr hd)).2.1.trans ((H t ht).2.2 i)
  · exact fun H ↦ ⟨_, H⟩

end SafeAutonomyCBF.RACBF.Gap
