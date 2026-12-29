module

public import ILeanSafeAutonomyCBF.EventDriven.Seven

set_option linter.style.header false

/-!
# Restarting event 7 after a zero of a physical column

Freeze the guard mode at the start of each common hold. The armed guard
watches the physical sign down to zero. In the band the guard watches the
remaining distance to the outer edge. Both signs of the physical column
must be allowed there. Only the guard uses the transformed signal.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.EventDriven.SignBand

/-- A fresh reference at zero now has guard value `η`. At either edge
the next hold is armed if the reset preserves the column magnitude. -/
def signal (η : ℝ) (c : ℝ → ℝ) (a t : ℝ) : ℝ :=
  if η ≤ |c a| then c t else η - |c t|

variable {η ρ L a b t : ℝ} {c d : ℝ → ℝ} {J : Type*}

private theorem continuous {T : Set ℝ} (hc : ContinuousOn c T) :
    ContinuousOn (signal η c a) T := by
  unfold signal
  by_cases h : η ≤ |c a|
  · simpa only [ite_eq_left h] using hc
  · simp only [ite_eq_right h]; exact continuousOn_const.sub hc.abs

private theorem nonzero (hp : 0 < η) : signal η c a a ≠ 0 := by
  unfold signal
  split
  · exact abs_pos.mp (hp.trans_le ‹_›)
  · exact (sub_pos.mpr (lt_of_not_ge ‹_›)).ne'

/-- Armed mode includes equality at the outer edge. -/
theorem first_zero (hp : 0 < η) (ha : η ≤ |c a|) (hc : ContinuousOn c (Icc a b)) :
    FirstAfter (SignEvent.Changed (signal η c a) a) a b ↔ FirstAfter (SignEvent.Zero c) a b := by
  have h : signal η c a = c := funext fun _ ↦ ite_eq_left ha
  rw [h]
  exact SignEvent.first_iff_zero hc (abs_pos.mp (hp.trans_le ha))

/-- In protected mode the guard is a closed threshold, even at a tangency. -/
theorem changed_iff (ha : |c a| < η) :
    SignEvent.Changed (signal η c a) a t ↔ η ≤ |c t| := by
  simp only [SignEvent.Changed, signal, ite_eq_right ha.not_ge, Real.sign_of_pos (sub_pos.mpr ha)]
  constructor
  · exact fun h ↦ le_of_not_gt fun ht ↦ h (Real.sign_of_pos (sub_pos.mpr ht))
  · intro ht he
    rcases ht.lt_or_eq with h | h
    · rw [Real.sign_of_neg (sub_neg.mpr h)] at he
      exact ((neg_neg_of_pos (zero_lt_one : (0 : ℝ) < 1)).trans zero_lt_one).ne he
    · rw [h, sub_self, Real.sign_zero] at he
      exact zero_ne_one he

/-- Continuity makes the first closed threshold hit an exact edge hit. -/
theorem first_edge (ha : |c a| < η) (hc : ContinuousOn c (Icc a b)) :
    FirstAfter (SignEvent.Changed (signal η c a) a) a b ↔
      FirstAfter (fun s ↦ |c s| = η) a b := by
  have eq : SignEvent.Zero (signal η c a) = (fun s ↦ |c s| = η) := by
    funext s
    simpa only [SignEvent.Zero, signal, ite_eq_right ha.not_ge, sub_eq_zero] using
      propext (eq_comm (a := η) (b := |c s|))
  rw [SignEvent.first_iff_zero (continuous hc) (nonzero ((abs_nonneg _).trans_lt ha)), eq]

/-- A reset may change the physical trace. Preserving the edge magnitude
is sufficient to re-arm the physical sign monitor on that new trace. -/
theorem restart (ha : |c a| < η) (hc : ContinuousOn c (Icc a b))
    (hit : FirstAfter (SignEvent.Changed (signal η c a) a) a b) (same : |d b| = |c b|) :
    signal η d b = d := by
  have hm : η ≤ |d b| := (same.trans ((first_edge ha hc).mp hit).2.1).symm.le
  exact funext fun _ ↦ ite_eq_left hm

/-- A competing event may truncate this hold. The bound includes its
terminal point, which may be tied with the edge event. -/
theorem within (ha : |c a| < η) (hc : ContinuousOn c (Icc a b))
    (hn : ∀ s ∈ Ioo a b, ¬ SignEvent.Changed (signal η c a) a s)
    (ht : t ∈ Icc a b) : |c t| ≤ η := by
  by_contra! h
  obtain ⟨s, hs, he⟩ := intermediate_value_Ioo ht.1
    (hc.abs.mono (Icc_subset_Icc le_rfl ht.2)) (show η ∈ Ioo |c a| |c t| from ⟨ha, h⟩)
  exact hn s ⟨hs.1, hs.2.trans_le ht.2⟩ ((changed_iff ha).mpr (le_of_eq he.symm))

/-- A two-sided contribution bound for either input sign in protected mode. -/
theorem cost (ha : |c a| < η) (hc : ContinuousOn c (Icc a b))
    (hn : ∀ s ∈ Ioo a b, ¬ SignEvent.Changed (signal η c a) a s)
    (ht : t ∈ Icc a b) (u : ℝ) : -(η * |u|) ≤ c t * u := by
  have hu : |c t * u| ≤ η * |u| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (within ha hc hn ht) (abs_nonneg _)
  exact (abs_le.mp hu).1

/-- The whole race still has a first event or permanent silence when
physical columns start at zero. -/
theorem seven_next {ι N : Type*} [Finite ι] [Finite N] [Finite J]
    {M : Monitor ι} {B : N → Monitor ι} {cols : J → ℝ → ℝ}
    (hm : M.Regular (Ici a)) (hi : M.Inside a)
    (hb : ∀ i, (B i).Regular (Ici a)) (hbi : ∀ i, (B i).Inside a)
    (hp : 0 < η) (hc : ∀ j, ContinuousOn (cols j) (Ici a)) :
    HasNextOrNone (seven M B (fun j ↦ signal η (cols j) a) a) a :=
  EventDriven.seven_next hm hi hb hbi (fun j ↦ continuous (hc j)) (fun _ ↦ nonzero hp)

/-- A common dwell certificate. After a reset inside the band the new
margin is the remaining distance to its edge. It equals `η` at zero. -/
theorem columnDwell {c : J → ℝ → ℝ}
    (hc : ∀ j, ContinuousOn (c j) (Icc a b)) (hm : ρ ≤ η)
    (hg : ∀ j, |c j a| < η → ρ ≤ η - |c j a|)
    (growth : ∀ j, ∀ s ∈ Icc a b, |c j s - c j a| ≤ L * (s - a)) :
    ColumnDwell (fun j ↦ signal η (c j) a) a b ρ L := by
  refine ⟨fun j ↦ continuous (hc j), ?_, ?_⟩
  · intro j
    unfold signal
    split
    · exact hm.trans ‹_›
    · exact (hg j (lt_of_not_ge ‹_›)).trans (le_abs_self _)
  · intro j s hs
    by_cases h : η ≤ |c j a|
    · simpa only [signal, ite_eq_left h] using growth j s hs
    · simp only [signal, ite_eq_right h, sub_sub_sub_cancel_left]
      apply le_trans _ (growth j s hs)
      rw [abs_sub_le_iff]
      exact ⟨(abs_sub_abs_le_abs_sub _ _).trans_eq (abs_sub_comm _ _),
        abs_sub_abs_le_abs_sub _ _⟩

end SafeAutonomyCBF.EventDriven.SignBand
