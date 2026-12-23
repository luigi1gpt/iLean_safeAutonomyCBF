module

import ILeanSafeAutonomyCBF.Learning.Replay
import ILeanSafeAutonomyCBF.Dynamics.ConstantInput
import all Tests.Counterexamples.ParameterSearch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 106: changing observation times changes the first-activation score

Extend counterexample 82 to an interval of parameters. Both observers use
the same optimal experiment. The grid stops before the terminal point,
and the continuous observer includes the endpoint with the last input.
-/

open Filter Topology Set SafeAutonomyCBF SafeAutonomyCBF.Learning ParameterSearchTests

namespace ActivationScoreTests

noncomputable section

def grid (p : ℝ) := if p = 1 / 2 then 2 else (1 : ℝ)

def B := O.offline () trial length univ true

variable {p : ℝ}

private theorem pos (hp : p ∈ Icc (1 / 2 : ℝ) (3 / 4)) : 0 < p := by linarith [hp.1]

private theorem lt_one (hp : p ∈ Icc (1 / 2 : ℝ) (3 / 4)) : p < 1 := by linarith [hp.2]

theorem full (hp : p ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
    trial p = path p ∧ length p = 3 := by
  simp [trial, length, lt_one hp, (lt_one hp).le]

/-- The optimizer saturates the hard lower bound whenever zero is infeasible. -/
private theorem unique_aux {x u : ℝ} (t : ℝ) (hu : u ∈ Icc (0 : ℝ) (13 / 16))
    (hb : 0 ≤ -1 + p * x + u) (hc : 2 * x * (-1 + u) + 1 / 2 * x ^ 2 ≤ 0)
    (hm : u = 0 ∨ -1 + p * x + u = 0) (z : ℝ × ℝ) :
    (O.problem p (t, x)).IsOptimal z ↔ z = (u, 0) := by
  have hopt := opt t hu hb hc hm
  refine ⟨fun hz ↦ ?_, fun he ↦ he.symm ▸ hopt⟩
  obtain ⟨hf, hr, _⟩ := Online.feasible_iff.mp hz.1
  have hn : 0 ≤ z.1 := hf.1
  specialize hr ()
  rw [row] at hr
  have hle : u ≤ z.1 := by rcases hm with h | h <;> linarith
  have hcost := hz.2 _ hopt.1
  rw [cost, cost] at hcost
  change z.1 ^ 2 + z.2 ^ 2 ≤ u ^ 2 + 0 ^ 2 at hcost
  have he : z.1 = u := by
    nlinarith [sq_nonneg z.2, mul_nonneg hu.1 (sub_nonneg.mpr hle)]
  rw [he] at hcost
  exact Prod.ext he (by change z.2 = 0; nlinarith)

private theorem third_input (hp : p ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
    1 - p * (1 - p) ∈ Icc (0 : ℝ) (13 / 16) := by
  constructor
  · nlinarith [sq_nonneg (p - 1 / 2)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hp.2) (show 0 ≤ p - 1 / 4 by linarith [hp.1])]

theorem unique (hp : p ∈ Icc (1 / 2 : ℝ) (3 / 4)) (n : ℕ) (hn : n < 3) (z : ℝ × ℝ) :
    (O.problem p (O.τ.tick n, (path p).x (O.τ.tick n))).IsOptimal z ↔ z = (path p).z n := by
  have h : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rw [tick]
  rcases h with rfl | rfl | rfl
  · norm_num [path]
    exact unique_aux _ (by norm_num) (by linarith [hp.1]) (by norm_num) (.inl rfl) _
  · norm_num [path]
    exact unique_aux _ ⟨by linarith [hp.2], by linarith [hp.1]⟩
      (by linarith) (by linarith [hp.1]) (.inr (by ring)) _
  · norm_num [path]
    refine unique_aux _ (third_input hp) (by linarith) ?_ (.inr (by ring)) _
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp.1) (sq_nonneg (1 - p)), sq_nonneg (1 - p)]

theorem solves (hp : p ∈ Icc (1 / 2 : ℝ) (3 / 4)) : O.Solves p (path p) where
  screened := screen _
  start := by rw [tick]; change (path p).x _ = 2; norm_num [path]
  optimal n hn := (unique hp n hn _).mpr rfl
  ode := motion p

/-- Uniqueness holds along any solution over these three actual holds. -/
theorem forced (hp : p ∈ Icc (1 / 2 : ℝ) (3 / 4)) {r : Trial ℝ ℝ} (h : O.Solves p r) :
    (∀ i < 3, r.z i = (path p).z i) ∧ EqOn r.x (path p).x (Icc 0 3) := by
  have same (n : ℕ) (hn : n ≤ 3) :
      (∀ i < n, r.z i = (path p).z i) ∧
        EqOn r.x (path p).x (Icc (O.τ.tick 0) (O.τ.tick n)) := by
    induction n with
    | zero =>
      refine ⟨by simp, ?_⟩
      intro t ht
      rw [Icc_self, mem_singleton_iff] at ht
      subst t
      exact h.start.trans (solves hp).start.symm
    | succ n ih =>
      obtain ⟨hz, he⟩ := ih (by omega)
      have he0 := he (right_mem_Icc.mpr (O.τ.strict.monotone (Nat.zero_le n)))
      have ho := h.optimal n hn
      rw [he0] at ho
      have hzn := (unique hp n hn _).mp ho
      have hx := h.ode n hn
      rw [hzn] at hx
      have eq := ControlAffineSystem.constantInput_unique hx (motion p n hn) he0
      constructor
      · intro i hi
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hl
        · exact hzn
        · exact hz i hl
      · intro t ht
        rcases le_total t (O.τ.tick n) with hl | hl
        · exact he ⟨ht.1, hl⟩
        · exact eq ⟨hl, ht.2⟩
  simpa only [tick, Nat.cast_zero, Nat.cast_ofNat] using same 3 le_rfl

theorem success (hp : p ∈ Icc (1 / 2 : ℝ) (3 / 4)) : A.success p := by
  refine ⟨(full hp).2, ?_, mem_univ _⟩
  rw [(full hp).1]
  exact solves hp

theorem sampled_first (hp : p ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
    (A.observe p).First (if p = 1 / 2 then 0 else 1) := by
  split
  · next he =>
      refine ⟨⟨⟨0, ?_, by simp⟩, ?_⟩, ?_⟩
      · change 0 < min (length p) 3
        rw [(full hp).2]
        decide
      · have h := sample_row p 0
        rw [Nat.cast_zero, (full hp).1] at h
        rw [h, he]
        norm_num [path]
      · rintro _ ⟨⟨n, _, rfl⟩, _⟩
        simp
  · next he =>
      refine ⟨⟨⟨1, ?_, by simp⟩, ?_⟩, ?_⟩
      · change 1 < min (length p) 3
        rw [(full hp).2]
        decide
      · have h := sample_row p 1
        rw [Nat.cast_one, (full hp).1] at h
        rw [h]
        norm_num [path]
      · rintro _ ⟨⟨n, _, rfl⟩, hn⟩
        rw [tick, sample_row, (full hp).1] at hn
        rw [tick]
        cases n with
        | zero =>
          norm_num [path] at hn
          exact (he (by linarith)).elim
        | succ n => exact_mod_cast Nat.succ_pos n

theorem grid_verified (hp : p ∈ Icc (1 / 2 : ℝ) (3 / 4)) : A.Verified (p, grid p) := by
  refine ⟨domain (pos hp), success hp, _, sampled_first hp, ?_⟩
  change (trial p).x _ = grid p
  rw [(full hp).1]
  unfold grid
  split <;> norm_num [path]

theorem continuous_observer (hp : p ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
    B.observe p = O.physical () p (path p) 3 := by
  change O.physical () p (trial p) (min (length p) 3) = _
  rw [(full hp).1, (full hp).2]
  rfl

private theorem held_residual (hp : p ∈ Icc (1 / 2 : ℝ) (3 / 4)) {n : ℕ} (hn : n < 3)
    {t : ℝ} (ht : t ∈ Ico (O.τ.tick n) (O.τ.tick (n + 1))) :
    (B.observe p).residual t = -1 + p * (path p).x t + ((path p).z n).1 := by
  have ht' := ht.2.trans_le (O.τ.strict.monotone hn)
  rw [continuous_observer hp]
  simp only [Online.physical, ite_eq_right ht'.ne, Online.hold, O.τ.hold_eq _ ht, row]

theorem first_segment (hp : p ∈ Icc (1 / 2 : ℝ) (3 / 4)) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) :
    (B.observe p).residual t = -1 + p * (2 - t) := by
  rw [held_residual hp (n := 0) (by decide) (by simpa using ht)]
  simp [path, ht.2.le]

theorem middle_segment (hp : p ∈ Icc (1 / 2 : ℝ) (3 / 4)) {t : ℝ}
    (ht : t ∈ Ico (1 : ℝ) 2) :
    (B.observe p).residual t = -p ^ 2 * (t - 1) := by
  rw [held_residual hp (n := 1) (by decide) (by norm_num; exact ht)]
  norm_num [path, ht.2.le]
  split
  · next h => rw [show t = 1 by linarith [ht.1]]; ring
  · ring

theorem last_segment (hp : p ∈ Icc (1 / 2 : ℝ) (3 / 4)) {t : ℝ}
    (ht : t ∈ Ico (2 : ℝ) 3) :
    (B.observe p).residual t = -p ^ 2 * (1 - p) * (t - 2) := by
  rw [held_residual hp (n := 2) (by decide) (by norm_num; exact ht)]
  norm_num [path, show ¬ t ≤ 1 by linarith [ht.1]]
  split
  · next h => rw [show t = 2 by linarith [ht.1]]; ring
  · ring

theorem event_bounds (hp : p ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
    2 - 1 / p ∈ Ico (0 : ℝ) 1 := by
  have h1 : 1 / p ≤ 2 := (div_le_iff₀ (pos hp)).mpr (by linarith [hp.1])
  have h2 : 1 < 1 / p := (lt_div_iff₀ (pos hp)).mpr (by linarith [hp.2])
  constructor <;> linarith

theorem physical_first (hp : p ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
    (B.observe p).First (2 - 1 / p) := by
  have ht := event_bounds hp
  have hw : (B.observe p).window = Icc 0 3 := by
    rw [continuous_observer hp]
    ext t
    norm_num [Online.physical]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hw]
    exact ⟨ht.1, by linarith [ht.2]⟩
  · rw [first_segment hp ht, sub_sub_cancel, mul_one_div, div_self (pos hp).ne']
    norm_num
  · rintro s ⟨hs, hzero⟩
    rw [hw] at hs
    by_contra! he
    rw [first_segment hp ⟨hs.1, he.trans ht.2⟩] at hzero
    have hgt : 1 / p < 2 - s := by linarith
    have hlt := (div_lt_iff₀ (pos hp)).mp hgt
    linarith

theorem physical_verified (hp : p ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
    B.Verified (p, 1 / p) := by
  refine ⟨domain (pos hp), success hp, _, physical_first hp, ?_⟩
  change (B.observe p).margin (2 - 1 / p) = 1 / p
  rw [continuous_observer hp]
  change (path p).x (2 - 1 / p) = 1 / p
  simp only [path, ite_eq_left (event_bounds hp).2.le, sub_sub_cancel]

private theorem limits {a b : ℝ} {f g : ℝ → ℝ} (hab : a < b)
    (h : EqOn f g (Ico a b)) (hc : Continuous g) :
    Tendsto f (𝓝[>] a) (𝓝 (g a)) ∧ Tendsto f (𝓝[<] b) (𝓝 (g b)) := by
  constructor
  · apply (hc.continuousWithinAt (x := a) (s := Ioi a)).tendsto.congr'
    filter_upwards [Ioo_mem_nhdsGT hab] with t ht using (h ⟨ht.1.le, ht.2⟩).symm
  · apply (hc.continuousWithinAt (x := b) (s := Iio b)).tendsto.congr'
    filter_upwards [Ico_mem_nhdsLT hab] with t ht using (h ht).symm

/-- At each switch the held residual has a negative left limit and jumps to zero.
Both the sampled value and the right limit use the newly selected control. -/
theorem switches (hp : p ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
    Tendsto (B.observe p).residual (𝓝[<] 1) (𝓝 (p - 1)) ∧
    (B.observe p).residual 1 = 0 ∧ Tendsto (B.observe p).residual (𝓝[>] 1) (𝓝 0) ∧
    Tendsto (B.observe p).residual (𝓝[<] 2) (𝓝 (-(p ^ 2))) ∧
    (B.observe p).residual 2 = 0 ∧ Tendsto (B.observe p).residual (𝓝[>] 2) (𝓝 0) := by
  have h0 := limits (g := fun t ↦ -1 + p * (2 - t)) zero_lt_one
    (fun _ h ↦ first_segment hp h) (by fun_prop)
  have h1 := limits (g := fun t ↦ -p ^ 2 * (t - 1)) one_lt_two
    (fun _ h ↦ middle_segment hp h) (by fun_prop)
  have h2 := limits (g := fun t ↦ -p ^ 2 * (1 - p) * (t - 2)) (show (2 : ℝ) < 3 by norm_num)
    (fun _ h ↦ last_segment hp h) (by fun_prop)
  rw [middle_segment hp (show (1 : ℝ) ∈ Ico 1 2 by norm_num),
    last_segment hp (show (2 : ℝ) ∈ Ico 2 3 by norm_num)]
  norm_num at h0 h1 h2 ⊢
  exact ⟨by simpa only [sub_eq_neg_add] using h0.2, h1.1, h1.2, h2.1⟩

/-- The terminal point uses the last applied input and has no new decision. -/
theorem endpoint (hp : p ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
    (3 : ℝ) ∉ (A.observe p).window ∧ (3 : ℝ) ∈ (B.observe p).window ∧
    (path p).x 3 = (1 - p) ^ 2 ∧
    (B.observe p).residual 3 = -p ^ 2 * (1 - p) ∧ (B.observe p).residual 3 < 0 := by
  have he : (B.observe p).residual 3 = -p ^ 2 * (1 - p) := by
    rw [continuous_observer hp]
    change O.value p () (3, (path p).x 3)
      (if (3 : ℝ) = O.τ.tick 3 then ((path p).z 2).1 else O.hold (path p) 3) = _
    rw [row]
    norm_num [path]
    ring
  refine ⟨?_, ?_, ?_, he, ?_⟩
  · change (3 : ℝ) ∉ O.τ.tick '' Iio (min (length p) 3)
    rintro ⟨n, hn, ht⟩
    have hlt : O.τ.tick n < O.τ.tick 3 := O.τ.strict (lt_of_lt_of_le hn (min_le_right _ _))
    rw [ht, tick] at hlt
    norm_num at hlt
  · rw [continuous_observer hp]
    norm_num [Online.physical]
  · norm_num [path]
    ring
  · rw [he]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos (pos hp)))
      (sub_pos.mpr (lt_one hp))

/-- Allowed inputs at the third decision, projected onto the physical actuator. -/
def inputs (p : ℝ) : Set ℝ :=
  {u ∈ O.S.inputs | 0 ≤ O.value p () (2, (trial p).x 2) u}

theorem input_set (hp : p ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
    inputs p = Icc (1 - p * (1 - p)) (13 / 16) := by
  ext u
  change (u ∈ Icc (0 : ℝ) (13 / 16) ∧ 0 ≤ O.value p () (2, (trial p).x 2) u) ↔ _
  rw [row, (full hp).1, show (path p).x 2 = 1 - p by norm_num [path]]
  constructor
  · exact fun h ↦ ⟨by linarith [h.2], h.1.2⟩
  · exact fun h ↦ ⟨⟨(third_input hp).1.trans h.1, h.2⟩, by linarith [h.1]⟩

/-- A smaller score can accompany a strictly smaller hard-input interval
at the same physical time on the two corresponding optimal trajectories. -/
theorem shrinks :
    A.Verified (1 / 2, 2) ∧ A.Verified (3 / 4, 1) ∧ B.Verified (3 / 4, 4 / 3) ∧
    inputs (1 / 2) = Icc (3 / 4) (13 / 16) ∧ inputs (3 / 4) = {13 / 16} ∧
    inputs (3 / 4) ⊂ inputs (1 / 2) := by
  have h1 : inputs (1 / 2) = Icc (3 / 4) (13 / 16) := by
    rw [input_set (by norm_num : (1 / 2 : ℝ) ∈ Icc (1 / 2) (3 / 4))]
    norm_num
  have h2 : inputs (3 / 4) = {13 / 16} := by
    rw [input_set (by norm_num : (3 / 4 : ℝ) ∈ Icc (1 / 2) (3 / 4))]
    norm_num
  refine ⟨seed, improved, ?_, h1, h2, ?_⟩
  · simpa using physical_verified (by norm_num : (3 / 4 : ℝ) ∈ Icc (1 / 2) (3 / 4))
  · rw [h1, h2]
    refine ⟨singleton_subset_iff.mpr (by norm_num), fun h ↦ ?_⟩
    have := h (show (3 / 4 : ℝ) ∈ Icc (3 / 4) (13 / 16) by norm_num)
    norm_num at this

end

end ActivationScoreTests
