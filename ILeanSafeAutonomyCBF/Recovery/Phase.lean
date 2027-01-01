module

public import ILeanSafeAutonomyCBF.Recovery.Recursion
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-! # A fixed-rank recovery phase

At entry select r and a positive *net* rate. Hold this choice through
the phase. Only the tail starting at r must start nonnegative. The
degree measured at the next restart may drop by more than one.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.Recovery

/-- A certificate for a supplied execution. Slopes are derivatives of the
actual auxiliary functions. No sign of any lower raw derivative is assumed. -/
structure Phase (m r : ℕ) (y : ℕ → ℝ → ℝ) (a d ε : ℝ) where
  pos : 0 < r
  le : r ≤ m
  rate : 0 < ε
  jet : JetOn m y a d
  ψ : ℕ → ℝ → ℝ
  slope : ℕ → ℝ → ℝ
  gain : ℕ → ℝ → ℝ
  base : ∀ t ∈ Icc a d, ψ 0 t = y 0 t
  deriv : ∀ i < m, ∀ t ∈ Icc a d, HasDerivWithinAt (ψ i) (slope i t) (Icc a d) t
  row : ∀ i < m, ∀ t ∈ Icc a d,
    ψ (i + 1) t = activeLayer r (i + 1) ε (gain i) (ψ i t) (slope i t)
  init : ∀ i, r ≤ i → i < m → 0 ≤ ψ i a
  sign : ∀ i, r ≤ i → i < m → ∀ t ∈ Icc a d, ψ i t < 0 → gain i (ψ i t) ≤ 0
  top : ∀ t ∈ Icc a d, 0 ≤ ψ m t

namespace Phase

variable {m r i : ℕ} {y : ℕ → ℝ → ℝ} {a d ε t : ℝ}

/-- At the top rank only the actual highest derivative needs a lower bound.
In particular, the tail initialization conditions are empty. -/
def highest (hm : 0 < m) (he : 0 < ε) (hj : JetOn m y a d)
    (hl : ∀ u ∈ Icc a d, ε ≤ y m u) : Phase m m y a d ε where
  pos := hm
  le := le_rfl
  rate := he
  jet := hj
  ψ i u := if i = m then y i u - ε else y i u
  slope i u := y (i + 1) u
  gain _ := id
  base _ _ := by simp [hm.ne]
  deriv i hi u hu := by simpa only [ite_eq_right hi.ne] using hj i hi u hu
  row i hi u _ := by
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hi) with h | h
    · change i + 1 = m at h
      simp [activeLayer, h]
    · simp [activeLayer, h, h.ne]
  init _ hlo hlt := False.elim (hlt.not_ge hlo)
  sign _ hlo hlt := False.elim (hlt.not_ge hlo)
  top u hu := by simpa using sub_nonneg.mpr (hl u hu)

variable (p : Phase m r y a d ε)

theorem recursion :
    RecursionOn m (fun _ ↦ r) ε y p.ψ p.slope p.gain a d :=
  ⟨p.base, p.deriv, p.row⟩

theorem preserves (lo : r ≤ i) (hi : i ≤ m) (ht : t ∈ Icc a d) : 0 ≤ p.ψ i t :=
  p.recursion.tail_nonneg p.init p.sign p.top lo hi ht

include p

/-- The lower bound on the true derivative is derived from the initialized
tail, rather than put into the phase certificate. -/
theorem net (had : a < d) (t : ℝ) (ht : t ∈ Icc a d) : ε ≤ y r t := by
  have h := p.preserves le_rfl p.le ht
  rwa [p.recursion.critical p.jet had p.pos p.le ht, sub_nonneg] at h

theorem previous : Evolves (y (r - 1)) (y r) a d := by
  have he := p.jet (r - 1) (Nat.sub_lt p.pos Nat.one_pos |>.trans_le p.le)
  rwa [Nat.sub_add_cancel p.pos] at he

/-- A phase may start exactly on the boundary of the previous level. -/
theorem estimate (had : a < d) (ht : t ∈ Icc a d) :
    ε * (t - a) ≤ y (r - 1) t - y (r - 1) a :=
  p.previous.growth (p.net had) (left_mem_Icc.mpr had.le) ht ht.1

theorem target {θ : ℝ} (had : a < d) (ht : a + (θ - y (r - 1) a) / ε ≤ d) :
    θ ≤ y (r - 1) d := by
  have hb := (div_le_iff₀ p.rate).mp (le_sub_iff_add_le'.mpr ht)
  linarith only [hb, p.estimate had (right_mem_Icc.mpr had.le)]

/-- A hit may occur precisely at the deadline. -/
theorem hit (hn : y (r - 1) a < 0) (hd : a + (-y (r - 1) a) / ε ≤ d) :
    ∃ s ∈ Icc a (a + (-y (r - 1) a) / ε), y (r - 1) s = 0 ∧
      (∀ u ∈ Ico a s, y (r - 1) u < 0) ∧ ∀ u ∈ Ioc s d, 0 < y (r - 1) u := by
  have had := (lt_add_of_pos_right a (div_pos (neg_pos.mpr hn) p.rate)).trans_le hd
  exact p.previous.crossing p.rate hn (p.net had) hd

/-- Strictly passing the zero deadline ensures a strictly smaller degree. -/
theorem drop (had : a < d) (ht : a + (-y (r - 1) a) / ε < d) :
    positiveDegree m y d < r := by
  have hb := (div_lt_iff₀ p.rate).mp (lt_sub_iff_add_lt'.mpr ht)
  apply (positiveDegree_lt_iff p.le).mpr
  exact ⟨r - 1, Nat.sub_lt p.pos Nat.one_pos, by
    linarith only [hb, p.estimate had (right_mem_Icc.mpr had.le)]⟩

/-- A positive target both decreases the degree and reserves margin for
a restart. The new upper rows still need to be initialized separately. -/
theorem reach {θ : ℝ} (h : positiveDegree m y a = r) (hθ : 0 < θ)
    (ht : a + (θ - y (r - 1) a) / ε ≤ d) :
    a < d ∧ θ ≤ y (r - 1) d ∧ positiveDegree m y d < r := by
  have h₀ : y (r - 1) a ≤ 0 := nonpos_before (m := m) (by
    rw [h]
    exact Nat.sub_lt p.pos Nat.one_pos)
  have had := (lt_add_of_pos_right a (div_pos (sub_pos.mpr (h₀.trans_lt hθ)) p.rate)).trans_le ht
  exact ⟨had, p.target had ht, p.drop had ((add_lt_add_right
    (div_lt_div_of_pos_right (by linarith only [hθ] : -y (r - 1) a < θ - y (r - 1) a)
      p.rate) a).trans_le ht)⟩

end Phase

end SafeAutonomyCBF.Recovery
