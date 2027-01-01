module

public import ILeanSafeAutonomyCBF.Recovery.Phase
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-! # Finite-time recovery of a high relative degree constraint

A step ends at a prescribed positive target deadline, not at a presumed
decrease of the positive degree. The auxiliary functions are local to each
step. Physical derivatives below m agree on overlaps, while the highest
derivative (and the input) may have distinct one-sided values.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.Recovery

variable {m r n : ℕ} {y z : ℕ → ℝ → ℝ} {a s d ε θ B L T : ℝ}

theorem positiveDegree_congr (h : ∀ i < m, y i a = z i a) :
    positiveDegree m y a = positiveDegree m z a := by
  by_cases ht : positiveDegree m y a = m
  · rw [ht, eq_comm, positiveDegree_eq_top_iff]
    exact fun i hi ↦ (h i hi) ▸ positiveDegree_eq_top_iff.mp ht i hi
  have hr := lt_of_le_of_ne (positiveDegree_le m y a) ht
  obtain ⟨hp, hn⟩ := (positiveDegree_eq_iff hr).mp rfl
  apply ((positiveDegree_eq_iff hr).mpr _).symm
  exact ⟨by rwa [← h _ hr], fun i hi ↦ by rw [← h i (hi.trans hr)]; exact hn i hi⟩

/-- Certificates for n consecutive phases. The budget is the sum of the
individual target deficits divided by their respective net rates.
The empty schedule imposes no terminal sign condition. -/
inductive Steps (m : ℕ) (y : ℕ → ℝ → ℝ) : ℝ → ℝ → ℕ → ℝ → Prop
  | nil (a : ℝ) : Steps m y a a 0 0
  | segment {r n : ℕ} {z : ℕ → ℝ → ℝ} {a s d ε θ B : ℝ}
      (p : Phase m r z a s ε)
      (link : ∀ i < m, ∀ u ∈ Icc a s, y i u = z i u)
      (h : positiveDegree m y a = r) (hθ : 0 < θ) (has : a < s)
      (ht : s = a + (θ - y (r - 1) a) / ε) (tail : Steps m y s d n B) :
      Steps m y a d (n + 1) ((θ - y (r - 1) a) / ε + B)

namespace Steps

/-- A convenient constructor when the same jet is used on both sides. -/
theorem cons (p : Phase m r y a s ε) (h : positiveDegree m y a = r) (hθ : 0 < θ)
    (ht : s = a + (θ - y (r - 1) a) / ε) (tail : Steps m y s d n B) :
    Steps m y a d (n + 1) ((θ - y (r - 1) a) / ε + B) :=
  .segment p (fun _ _ _ _ ↦ rfl) h hθ (p.reach h hθ ht.ge).1 ht tail

variable (hs : Steps m y a d n B)

include hs

theorem elapsed : a ≤ d ∧ d = a + B := by
  induction hs with
  | nil => exact ⟨le_rfl, (add_zero _).symm⟩
  | segment _ _ _ _ has ht _ ih =>
    exact ⟨has.le.trans ih.1, by rw [ih.2, ht, add_assoc]⟩

/-- Strict progress at restarts bounds the count, even if ranks are skipped. -/
theorem rank_bound : positiveDegree m y d + n ≤ positiveDegree m y a := by
  induction hs with
  | nil => exact le_rfl
  | @segment r n z a s d ε θ B p link h hθ has ht _ ih =>
    have ha := left_mem_Icc.mpr has.le
    have hd := right_mem_Icc.mpr has.le
    have ha' := positiveDegree_congr (fun i hi ↦ link i hi a ha)
    have hd' := positiveDegree_congr (fun i hi ↦ link i hi s hd)
    have hlt : r - 1 < m := (Nat.sub_lt p.pos Nat.one_pos).trans_le p.le
    rw [link _ hlt a ha] at ht
    have hdrop := (p.reach (ha'.symm.trans h) hθ ht.ge).2.2
    omega

theorem finish (hm : 0 < m) (hn : positiveDegree m y a ≤ n) :
    0 < y 0 d ∧ d = a + B := by
  have := hs.rank_bound
  exact ⟨(positiveDegree_zero_iff hm).mp (by omega), hs.elapsed.2⟩

theorem continuous (hm : 0 < m) : ContinuousOn (y 0) (Icc a d) := by
  induction hs with
  | nil => simp
  | @segment r n z a s d ε θ B p link h hθ has ht tail ih =>
    have hc : ContinuousOn (y 0) (Icc a s) := fun t hmem ↦
      ((p.jet 0 hm t hmem).congr_of_mem (link 0 hm) hmem).continuousWithinAt
    rw [← Icc_union_Icc_eq_Icc has.le tail.elapsed.1]
    exact hc.union_of_isClosed ih isClosed_Icc isClosed_Icc

/-- From negative data, strict recovery implies a *first* zero strictly
before the end of the sum of the positive-target budgets. -/
theorem first_contact (hm : 0 < m) (h₀ : y 0 a < 0) (hp : 0 < y 0 d) :
    ∃ t ∈ Ico a (a + B), y 0 t = 0 ∧ ∀ u ∈ Ico a t, y 0 u < 0 := by
  rw [← hs.elapsed.2]
  have hc := hs.continuous hm
  have zero {u} (hu : u ∈ Icc a d) (hn : 0 ≤ y 0 u) :
      ∃ t ∈ Icc a u, y 0 t = 0 :=
    intermediate_value_Icc hu.1 (hc.mono (Icc_subset_Icc le_rfl hu.2))
      (show (0 : ℝ) ∈ Icc (y 0 a) (y 0 u) from ⟨h₀.le, hn⟩)
  obtain ⟨v, hv, hv₀⟩ := zero (right_mem_Icc.mpr hs.elapsed.1) hp.le
  have hz : IsClosed {u ∈ Icc a d | y 0 u = 0} :=
    isClosed_Icc.isClosed_eq hc continuousOn_const
  obtain ⟨t, ⟨ht, ht₀⟩, hmin⟩ := (isCompact_Icc.of_isClosed_subset hz
    (fun _ hu ↦ hu.1)).exists_isLeast ⟨v, hv, hv₀⟩
  have htd : t < d := ht.2.lt_of_ne fun he ↦ hp.ne (he ▸ ht₀.symm)
  refine ⟨t, ⟨ht.1, htd⟩, ht₀, fun u hu ↦ lt_of_not_ge fun hn ↦ ?_⟩
  obtain ⟨w, hw, hw₀⟩ := zero ⟨hu.1, (hu.2.trans htd).le⟩ hn
  exact hu.2.not_ge ((hmin ⟨⟨hw.1, hw.2.trans (hu.2.trans htd).le⟩, hw₀⟩).trans hw.2)

/-- Returning to ordinary HOCBF control needs the *new* higher initial
layers. The recovered value supplies just the zeroth one. -/
theorem safe_after {ψ gain : ℕ → ℝ → ℝ} (hm : 0 < m) (hn : positiveDegree m y a ≤ n)
    (join : ψ 0 d = y 0 d)
    (hd : ∀ i < m, ∀ t ∈ Icc d T,
      HasDerivWithinAt (ψ i) (ψ (i + 1) t - gain i (ψ i t)) (Icc d T) t)
    (init : ∀ i, 0 < i → i < m → 0 ≤ ψ i d)
    (sign : ∀ i < m, ∀ t ∈ Icc d T, ψ i t < 0 → gain i (ψ i t) ≤ 0)
    (top : ∀ t ∈ Icc d T, 0 ≤ ψ m t) :
    ∀ i < m, ∀ t ∈ Icc d T, 0 ≤ ψ i t := by
  refine hobf_chain_nonneg hd ?_ sign top
  intro i hi
  rcases i.eq_zero_or_pos with h | h
  · rw [h, join]
    exact (hs.finish hm hn).1.le
  exact init i h hi

end Steps

/-- A local continuation criterion on a chosen set of possible restart
times. No phase is required at rank zero. A phase need not use the same
target or net growth rate as its predecessor. -/
def CanAdvance (m : ℕ) (y : ℕ → ℝ → ℝ) (starts : Set ℝ) (T L : ℝ) : Prop :=
  ∀ a ∈ starts, ∀ r, positiveDegree m y a = r → 0 < r → a + r * L ≤ T →
    ∃ s ∈ starts, ∃ ε θ, Nonempty (Phase m r y a s ε) ∧ 0 < θ ∧
      s = a + (θ - y (r - 1) a) / ε ∧ s ≤ a + L

/-- Finite recovery from local continuation, without a given number of phases,
terminal rank or terminal positivity hypothesis. -/
theorem recovery_by {starts : Set ℝ} (hm : 0 < m) (hL : 0 ≤ L)
    (rule : CanAdvance m y starts T L) (ha : a ∈ starts)
    (time : a + positiveDegree m y a * L ≤ T) :
    ∃ d n B, Steps m y a d n B ∧ n ≤ positiveDegree m y a ∧
      B ≤ positiveDegree m y a * L ∧ d = a + B ∧ d ≤ T ∧ 0 < y 0 d := by
  generalize hr : positiveDegree m y a = r at time ⊢
  induction r using Nat.strong_induction_on generalizing a with
  | ind r ih =>
    rcases r.eq_zero_or_pos with h | h
    · rw [h] at hr time ⊢
      simp only [Nat.cast_zero, zero_mul, add_zero] at time
      exact ⟨a, 0, 0, .nil _, le_rfl, by simp, by simp, time,
        (positiveDegree_zero_iff hm).mp hr⟩
    obtain ⟨s, hs, ε, θ, ⟨p⟩, hp, he, hl⟩ := rule a ha r hr h time
    have hdrop := (p.reach hr hp he.ge).2.2
    have hcount : (positiveDegree m y s : ℝ) + 1 ≤ r := by exact_mod_cast hdrop
    have hmul := mul_le_mul_of_nonneg_right hcount hL
    rw [add_mul, one_mul] at hmul
    obtain ⟨d, n, B, tail, hn, hb, hd, hT, hy⟩ :=
      ih _ hdrop hs rfl (by linarith only [hmul, time, hl])
    refine ⟨d, n + 1, _, Steps.cons p hr hp he tail, by omega, ?_, ?_, hT, hy⟩
    · linarith only [he, hl, hmul, hb]
    · rw [hd, he, add_assoc]

end SafeAutonomyCBF.Recovery
