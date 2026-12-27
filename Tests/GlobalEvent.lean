module

import ILeanSafeAutonomyCBF.EventDriven.Seven
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A sign guard alone wins. These are traces on individual holds,
not a claim that a fixed physical input column jumps after a reset. -/

open Set Filter SafeAutonomyCBF.EventDriven SafeAutonomyCBF.SampledData

namespace GlobalEventTests

noncomputable section

def M : Monitor Unit :=
  ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1⟩

def H : HighMonitor Unit 2 :=
  ⟨fun _ _ ↦ 0, fun _ _ _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ 1, fun _ _ ↦ 1, fun _ ↦ 1⟩

def τ := Schedule.periodic 0 1 zero_lt_one
def c (n : ℕ) (_ : Unit) (t : ℝ) := τ.tick (n + 1) - t

theorem step (n : ℕ) : τ.tick (n + 1) = τ.tick n + 1 := by simp [τ, Schedule.periodic]

theorem face (n : ℕ) : FaceDwell (fun _ ↦ 0) 1 (τ.tick n) (τ.tick (n + 1)) 1 1 :=
  ⟨by norm_num, fun _ ht ↦ by simpa using sub_nonneg.mpr ht.1⟩

theorem column (n : ℕ) : ColumnDwell (c n) (τ.tick n) (τ.tick (n + 1)) 1 1 := by
  refine ⟨fun _ ↦ (continuous_const.sub continuous_id).continuousOn, ?_, ?_⟩
  · intro j
    simp [c, step]
  · intro j t ht
    rw [c, c, abs_le]
    constructor <;> linarith [ht.1]

theorem changed (n : ℕ) (j : Unit) :
    FirstAfter (SignEvent.Changed (c n j) (τ.tick n)) (τ.tick n) (τ.tick (n + 1)) := by
  apply (SignEvent.first_iff_zero ((column n).continuous j) (by simp [c, step])).mpr
  exact ⟨τ.strict n.lt_succ_self, sub_self _, fun _ ht ↦ (sub_pos.mpr ht.2).ne'⟩

theorem first (n : ℕ) :
    FirstAfter (seven M (fun _ : Bool ↦ M) (c n) (τ.tick n)) (τ.tick n) (τ.tick (n + 1)) := by
  refine ⟨τ.strict n.lt_succ_self, .inr (.inr ⟨(), (changed n ()).2.1⟩), ?_⟩
  intro t ht
  have hi : M.Inside t := by norm_num [Monitor.Inside, M]
  rintro (⟨_, h⟩ | h | ⟨j, h⟩)
  · exact hi.not_hit h
  · exact hi.not_hit h
  · exact (changed n j).2.2 t ht h

theorem high_first (n : ℕ) :
    FirstAfter (race (fun _ : Bool ↦ H.Hit) (switches (c n) (τ.tick n)))
      (τ.tick n) (τ.tick (n + 1)) := by
  refine ⟨τ.strict n.lt_succ_self, .inr ⟨(), (changed n ()).2.1⟩, ?_⟩
  rintro t ht (⟨_, h⟩ | ⟨j, h⟩)
  · exact (show H.Inside t by norm_num [HighMonitor.Inside, H]).not_hit h
  · exact (changed n j).2.2 t ht h

theorem diverges : Tendsto (fun n ↦ ∑ _k ∈ Finset.range n, (1 : ℝ) / 1) atTop atTop := by
  simpa using (tendsto_natCast_atTop_atTop (R := ℝ))

theorem sign_only_covers : τ.Covers (Ici (τ.tick 0)) :=
  seven_covers (τ := τ) (ego := fun _ ↦ M) (peers := fun _ (_ : Bool) ↦ M)
    (margin := fun _ ↦ 1) (speed := fun _ ↦ 1) (cols := c)
    (fun n ↦ ⟨fun _ ↦ face n, fun _ ↦ face n, fun _ ↦ face n⟩)
    (fun n _ ↦ ⟨fun _ ↦ face n, fun _ ↦ face n, fun _ ↦ face n⟩)
    column (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) first diverges

theorem high_sign_only_covers : τ.Covers (Ici (τ.tick 0)) :=
  high_race_covers (τ := τ) (m := fun _ : Bool ↦ 2) (pairs := fun _ _ ↦ H)
    (margin := fun _ ↦ 1) (speed := fun _ ↦ 1) (cols := c)
    (fun n _ ↦ ⟨fun _ ↦ face n, fun _ _ _ _ ↦ face n, fun _ ↦ face n⟩)
    column (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) high_first diverges

/-- The ego remains visible with no neighbors. The additional family here is silent. -/
theorem no_neighbors (A : Monitor Unit) (hr : A.Regular (Ici 0)) (hi : A.Inside 0) :
    HasNextOrNone (seven A (fun _ : Empty ↦ M) (fun _ : Unit ↦ fun _ ↦ 1) 0) 0 ∧
    seven A (fun _ : Empty ↦ M) (fun _ : Unit ↦ fun _ ↦ 1) 0 = A.Hit := by
  refine ⟨seven_next hr hi (fun i ↦ i.elim) (fun i ↦ i.elim)
    (fun _ ↦ continuousOn_const) (fun _ ↦ one_ne_zero), ?_⟩
  funext t
  simp [seven, switches, race, SignEvent.Changed]

end

end GlobalEventTests
