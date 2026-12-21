module

import ILeanSafeAutonomyCBF.Learning.Replay
import ILeanSafeAutonomyCBF.Dynamics.ConstantInput
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexamples 82–83: the classifier, first score and the retry

Three unit holds. The input is selected by the actual QP, not by a
preassigned policy. The last control in a failed trial is never used.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.Learning

namespace ParameterSearchTests

noncomputable section

def plant : ControlAffineSystem ℝ ℝ where
  f := fun _ ↦ -1
  g := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  inputs := Icc 0 (13 / 16)
  closed_inputs := isClosed_Icc
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def O : Online ℝ ℝ ℝ Unit where
  S := plant
  τ := SampledData.Schedule.periodic 0 1 zero_lt_one
  steps := 3
  initial := 2
  b := fun _ ↦ Prod.snd
  Family := Unit
  kind := id
  order := fun _ ↦ 1
  scale := fun p _ _ ↦ p
  exponent := fun _ _ _ ↦ 1
  V := fun x ↦ x ^ 2
  rate := 1 / 2
  C := fun x ↦ x ^ 2
  weight := 1
  weight_nonneg := zero_le_one

@[simp] theorem tick (n : ℕ) : O.τ.tick n = n := by
  simp [O, SampledData.Schedule.periodic]

theorem screen (p : ℝ) : O.InitialOK p := by
  intro j
  refine ⟨Nat.zero_lt_one, ?_⟩
  intro i hi
  change i < 1 at hi
  have : i = 0 := by omega
  subst i
  exact (show (0 : ℝ) ≤ 2 by norm_num)

theorem row (p t x u : ℝ) : O.value p () (t, x) u = -1 + p * x + u := by
  change totalDerivative plant.timeDrift Prod.snd (t, x) + powerGain p 1 x +
    plant.timeLieG Prod.snd (t, x) u = _
  rw [totalDerivative, fderiv_snd, timeLieG, lieG]
  change -1 + powerGain p 1 x + (fderiv ℝ (fun z : ℝ ↦ z) x) u = _
  rw [fderiv_fun_id]
  simp only [powerGain, Real.rpow_one, ContinuousLinearMap.id_apply]
  split <;> ring

theorem soft (x u : ℝ) : O.S.clfValue O.V O.rate x u =
    2 * x * (-1 + u) + 1 / 2 * x ^ 2 := by
  unfold clfValue lieG lieF
  have h := ((hasFDerivAt_id (𝕜 := ℝ) x).pow 2).fderiv
  change fderiv ℝ (fun x : ℝ ↦ id x ^ 2) x (-1) +
    fderiv ℝ (fun x : ℝ ↦ id x ^ 2) x u + 1 / 2 * x ^ 2 = _
  rw [h]
  simp
  ring

theorem cost (p t x : ℝ) (z : ℝ × ℝ) : (O.problem p (t, x)).cost z = z.1 ^ 2 + z.2 ^ 2 := by
  change ‖z.1‖ ^ 2 + 1 * z.2 ^ 2 = _
  rw [Real.norm_eq_abs, sq_abs, one_mul]

theorem opt {p x u : ℝ} (t : ℝ) (hu : u ∈ Icc (0 : ℝ) (13 / 16))
    (hb : 0 ≤ -1 + p * x + u) (hc : 2 * x * (-1 + u) + 1 / 2 * x ^ 2 ≤ 0)
    (hm : u = 0 ∨ -1 + p * x + u = 0) :
    (O.problem p (t, x)).IsOptimal (u, 0) := by
  refine ⟨Online.feasible_iff.mpr ⟨hu, fun _ ↦ (row _ _ _ _).symm ▸ hb, ?_⟩, ?_⟩
  · exact (soft x u).trans_le hc
  intro z hz
  obtain ⟨h, hv, _⟩ := Online.feasible_iff.mp hz
  have h0 : 0 ≤ z.1 := h.1
  specialize hv ()
  rw [row] at hv
  have hle : u ≤ z.1 := by rcases hm with h' | h' <;> linarith
  rw [cost, cost]
  change u ^ 2 + 0 ^ 2 ≤ _
  nlinarith [sq_le_sq' (by linarith [hu.1] : -z.1 ≤ u) hle, sq_nonneg z.2]

/-- A schedule of commands cannot alter the uniquely determined endpoint. -/
theorem next_state {p : ℝ} {r : Trial ℝ ℝ} (h : O.Solves p r) {n : ℕ} (hn : n < 3) :
    r.x (n + 1 : ℕ) = r.x n + (-1 + (r.z n).1) := by
  let v := -1 + (r.z n).1
  let y : ℝ → ℝ := fun t ↦ r.x n + v * (t - n)
  have hy : IsSolutionOn (O.S.closedLoop fun _ ↦ (r.z n).1) y (Icc (n : ℝ) ↑(n + 1)) := by
    intro t _
    change HasDerivWithinAt y v _ t
    simpa only [mul_one] using
      ((((hasDerivAt_id' t).sub_const (n : ℝ)).const_mul v).const_add (r.x n)).hasDerivWithinAt
        (s := Icc (n : ℝ) ↑(n + 1))
  have hx := h.ode n hn
  rw [tick, tick] at hx
  have heq := constantInput_unique hx hy (by simp [y])
  have endpt := heq (right_mem_Icc.mpr (by exact_mod_cast n.le_succ))
  simpa [y, v] using endpt

theorem forced_zero {p t x : ℝ} {z : ℝ × ℝ}
    (h : (O.problem p (t, x)).IsOptimal z) (hx : x = 2 ∨ x = 1) (hp : 1 ≤ p) :
    z.1 = 0 := by
  have h0 := opt (p := p) (x := x) (u := 0) t (by norm_num)
    (by rcases hx with rfl | rfl <;> linarith)
    (by rcases hx with rfl | rfl <;> norm_num) (.inl rfl)
  have hc := h.2 _ h0.1
  rw [cost, cost] at hc
  norm_num at hc
  nlinarith [sq_nonneg z.2, sq_nonneg z.1]

theorem impossible {p : ℝ} (hp : 1 ≤ p) : ¬ O.Feasible p := by
  rintro ⟨r, hr⟩
  have start : r.x 0 = 2 := by
    have hs := hr.start
    rw [tick, Nat.cast_zero] at hs
    exact hs
  have ho (k : ℕ) (hk : k < 3) := hr.optimal k hk
  simp only [tick] at ho
  have f0 := forced_zero (ho 0 (by decide)) (.inl (by simpa using start)) hp
  have x1 := next_state hr (n := 0) (by decide)
  norm_num [f0, start] at x1
  have f1 := forced_zero (ho 1 (by decide)) (.inr (by simpa using x1)) hp
  have x2 := next_state hr (n := 1) (by decide)
  norm_num [f1, x1] at x2
  have h2 := hr.sample (n := 2) (by decide)
  have hbound : (r.z 2).1 ≤ 13 / 16 := h2.1.2
  have hrow := h2.2.1 ()
  rw [row] at hrow
  norm_num [x2] at hrow
  linarith

/-- Replay on the tested slice. For p ≥ 1 stop at time 2. -/
def path (a : ℝ) : Trial ℝ ℝ where
  x t := if t ≤ 1 then 2 - t else if t ≤ 2 then 1 - a * (t - 1)
    else 1 - a - a * (1 - a) * (t - 2)
  z n := (if n = 0 then 0 else if n = 1 then 1 - a else 1 - a * (1 - a), 0)

theorem piece {x : ℝ → ℝ} {u a b y : ℝ}
    (heq : ∀ t ∈ Icc a b, x t = y + (-1 + u) * (t - a)) :
    IsSolutionOn (O.S.closedLoop fun _ ↦ u) x (Icc a b) := by
  intro t ht
  change HasDerivWithinAt x (-1 + u) _ t
  have hd := ((((hasDerivAt_id' t).sub_const a).const_mul (-1 + u)).const_add y)
  rw [mul_one] at hd
  exact hd.hasDerivWithinAt.congr heq (heq t ht)

theorem motion (a : ℝ) (n : ℕ) (hn : n < 3) :
    IsSolutionOn (O.S.closedLoop fun _ ↦ ((path a).z n).1) (path a).x
      (Icc (O.τ.tick n) (O.τ.tick (n + 1))) := by
  rw [tick, tick]
  have h : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases h with rfl | rfl | rfl
  · apply piece (y := 2)
    intro t ht
    norm_num at ht
    simp [path, ht.2]
    ring
  · apply piece (y := 1)
    intro t ht
    norm_num at ht
    norm_num [path, ht.2]
    split
    · have : t = 1 := by linarith [ht.1]
      rw [this]
      ring
    · ring
  · apply piece (y := 1 - a)
    intro t ht
    norm_num at ht
    have h1 : ¬ t ≤ 1 := by linarith [ht.1]
    norm_num [path, h1]
    split
    · have : t = 2 := by linarith [ht.1]
      rw [this]
      ring
    · ring

theorem complete {p : ℝ} (hp : p = 1 / 2 ∨ p = 3 / 4) : O.Solves p (path p) where
  screened := screen _
  start := by rw [tick]; change (path p).x _ = 2; norm_num [path]
  optimal n hn := by
    change n < 3 at hn
    have h : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rw [tick]
    rcases hp with rfl | rfl <;> rcases h with rfl | rfl | rfl <;>
      norm_num [path] <;> apply opt <;> norm_num
  ode := motion p

theorem failed_prefix {p : ℝ} (hp : 1 ≤ p) (n : ℕ) (hn : n < 2) :
    (O.problem p (O.τ.tick n, (path 1).x (O.τ.tick n))).IsOptimal ((path 1).z n) ∧
    IsSolutionOn (O.S.closedLoop fun _ ↦ ((path 1).z n).1) (path 1).x
      (Icc (O.τ.tick n) (O.τ.tick (n + 1))) := by
  refine ⟨?_, motion 1 n (by omega)⟩
  have h : n = 0 ∨ n = 1 := by omega
  rw [tick]
  rcases h with rfl | rfl <;> norm_num [path] <;> apply opt <;> norm_num <;> linarith

def trial (p : ℝ) := path (min p 1)
def length (p : ℝ) : ℕ := if p < 1 then 3 else 2
def A := O.offline () trial length univ false
def H (p : ℝ) := 3 / 2 - p

theorem domain {p : ℝ} (hp : 0 < p) : p ∈ A.domain :=
  ⟨fun _ _ _ ↦ ⟨hp, le_rfl⟩, screen _⟩

theorem good {p : ℝ} (hp : p = 1 / 2 ∨ p = 3 / 4) : A.success p := by
  have h : p < 1 := by rcases hp with rfl | rfl <;> norm_num
  refine ⟨?_, ?_, mem_univ _⟩
  · change length p = 3
    simp [length, h]
  · rw [trial, min_eq_left h.le]
    exact complete hp

theorem bad {p : ℝ} (hp : 1 ≤ p) : ¬ A.success p :=
  fun h ↦ impossible hp ⟨_, h.2.1⟩

theorem sample_row (p : ℝ) (n : ℕ) :
    (A.observe p).residual n =
      -1 + p * (trial p).x n + ((trial p).z n).1 := by
  change O.value p () (n, (trial p).x n) (O.τ.hold _ n) = _
  have hh := O.τ.hold_tick (fun k ↦ ((trial p).z k).1) n
  rw [tick] at hh
  rw [row, hh]

theorem score_half : (A.observe (1 / 2)).Score 2 := by
  refine ⟨0, ⟨⟨⟨0, ?_, by simp⟩, ?_⟩, ?_⟩, ?_⟩
  · change 0 < min (length (1 / 2)) 3
    norm_num [length]
  · simpa [trial, path] using (show (A.observe (1 / 2)).residual (0 : ℕ) = 0 by
      rw [sample_row]; norm_num [trial, path])
  · rintro _ ⟨⟨n, _, rfl⟩, _⟩
    simp
  · change (trial (1 / 2)).x 0 = 2
    norm_num [trial, path]

theorem score_one {p : ℝ} (hp : p = 3 / 4 ∨ p = 1) : (A.observe p).Score 1 := by
  refine ⟨1, ⟨⟨⟨1, ?_, by simp⟩, ?_⟩, ?_⟩, ?_⟩
  · change 1 < min (length p) 3
    rcases hp with rfl | rfl <;> norm_num [length]
  · have h := sample_row p 1
    rw [Nat.cast_one] at h
    rw [h]
    rcases hp with rfl | rfl <;> norm_num [trial, path]
  · rintro _ ⟨⟨n, _, rfl⟩, he⟩
    rw [tick, sample_row] at he
    rw [tick]
    cases n with
    | zero => rcases hp with rfl | rfl <;> norm_num [trial, path] at he
    | succ n => exact_mod_cast Nat.succ_pos n
  · change (trial p).x 1 = 1
    norm_num [trial, path]


theorem seed : A.Verified (1 / 2, 2) := ⟨domain (by norm_num), good (.inl rfl), score_half⟩

theorem improved : A.Verified (3 / 4, 1) :=
  ⟨domain (by norm_num), good (.inr rfl), score_one (.inl rfl)⟩

/-- 82. The fit is perfect on a balanced set. The false positive even has
a smaller observed distance than the complete feasible seed. -/
theorem perfect_fit_fails :
    A.Fits H {1 / 2, 2} ∧ A.label (1 / 2) = some 1 ∧ A.label 2 = some (-1) ∧
    A.Predicted H (1, 1) ∧ ¬ O.Feasible 1 ∧ ¬ A.Sound H := by
  have h1 : 0 ≤ H 1 := by norm_num [H]
  refine ⟨?_, Offline.label_positive_iff.mpr ⟨seed.1, seed.2.1⟩,
    Offline.label_negative_iff.mpr ⟨domain (by norm_num), bad (by norm_num)⟩,
    ⟨domain zero_lt_one, h1, score_one (.inr rfl)⟩, impossible le_rfl,
    fun hs ↦ bad le_rfl (hs 1 (domain zero_lt_one) h1)⟩
  intro p hp
  rcases hp with h | h
  · subst p
    exact ⟨seed.1, iff_of_true (by norm_num [H]) seed.2.1⟩
  · have : p = 2 := h
    subst p
    exact ⟨domain (by norm_num), iff_of_false (by norm_num [H]) (bad (by norm_num))⟩

/-- This forward difference uses two successful SP1 evaluations. -/
theorem secant : Secant A (1 / 2, 2) 1 (1 / 4) (-4) := by
  refine ⟨by norm_num, 1, ?_, by norm_num⟩
  convert improved using 2
  norm_num

def slope : ℝ →L[ℝ] ℝ := (-4 : ℝ) • ContinuousLinearMap.id ℝ ℝ

def search (h : ℝ) (hh : 0 < h) : Search ℝ where
  H := H
  β := id
  box := Icc (-(1 / 2)) (1 / 2)
  step := h
  positive := hh
  estimate := fun _ _ ↦ some slope

theorem box_min : MinimizesSlope (Icc (-(1 / 2)) (1 / 2)) slope (1 / 2) := by
  refine ⟨⟨by norm_num, le_rfl⟩, isMinOn_iff.mpr ?_⟩
  intro v hv
  change -4 * (1 / 2) ≤ -4 * v
  linarith [hv.2]

theorem guided_min : MinimizesSlope
    (guidedDirections H id (Icc (-(1 / 2)) (1 / 2)) (1 / 2)) slope (1 / 2) := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) (1 / 2 : ℝ)).const_sub (3 / 2)
  refine ⟨⟨box_min.1, h.differentiableAt, ?_⟩, isMinOn_iff.mpr ?_⟩
  · unfold H
    erw [h.fderiv]
    norm_num
  · exact fun v hv ↦ isMinOn_iff.mp box_min.2 v hv.1

theorem retry : (search 1 zero_lt_one).Proposes A 1 (1 / 2) 1 := by
  refine ⟨slope, 1 / 2, rfl, guided_min, Or.inr ⟨?_, 1 / 2, box_min, ?_⟩⟩
  · have he : (1 / 2 : ℝ) + (search 1 zero_lt_one).step • (1 / 2 : ℝ) = 1 := by
      norm_num [search]
    rw [he]
    exact fun hs ↦ bad le_rfl hs.2
  · norm_num [search]

/-- 83. Both LPs lead to p=1. A prefix-only retry beats the incumbent,
but the corrected run refuses it. A smaller step reaches p=3/4. -/
theorem retry_requires_validation :
    (search 1 zero_lt_one).Proposes A 1 (1 / 2) 1 ∧
    (A.observe 1).Score 1 ∧ (1 : ℝ) < 2 ∧ ¬ A.Verified (1, 1) ∧
    (search 1 zero_lt_one).Run A 1 (1 / 2, 2) (1 / 2, 2) ∧
    (search (1 / 2) (by norm_num)).Run A 1 (1 / 2, 2) (3 / 4, 1) := by
  refine ⟨retry, score_one (.inr rfl), by norm_num, fun hv ↦ bad le_rfl hv.2.1,
    .stop retry ?_, .update (y := (3 / 4, 1)) ?_ ⟨improved, by norm_num⟩ (.done _)⟩
  · rintro ⟨_, hv, _⟩
    exact bad le_rfl hv.2.1
  · refine ⟨slope, 1 / 2, rfl, guided_min, Or.inl ?_⟩
    have he : (1 / 2 : ℝ) + (1 / 2 : ℝ) • (1 / 2 : ℝ) = 3 / 4 := by norm_num
    change ((1 / 2 : ℝ) + (1 / 2 : ℝ) • (1 / 2 : ℝ)) ∈ A.domain ∧ _
    simp only [search, he]
    exact ⟨improved.1, improved.2.1, trivial⟩

/-- The retained point can be strictly suboptimal even after both LPs are solved. -/
example : ¬ Offline.Best A.Verified (1 / 2, 2) := by
  intro h
  have := h.2 _ improved
  norm_num at this


/-- The error survives continuous enforcement, independently of discretization. -/
def curve (s : ℝ) := 1 / 2 + (1 / 2) * s

theorem continuous_false_positive :
    IsParameterFlow curve (fun _ ↦ 1 / 2) (1 / 2) 0 1 ∧
    (∀ s ∈ Icc (0 : ℝ) 1, 0 < H (curve s) ∧
      (1 / 2 : ℝ) ∈ guidedDirections H id (Icc (-(1 / 2)) (1 / 2)) (curve s)) ∧
    O.Feasible (curve 0) ∧ ¬ O.Feasible (curve 1) := by
  refine ⟨⟨by norm_num [curve], ?_⟩, ?_, ?_, ?_⟩
  · intro s _
    change HasDerivWithinAt (fun x : ℝ ↦ 1 / 2 + (1 / 2) * x) _ _ _
    simpa only [mul_one] using
      ((((hasDerivAt_id' s).const_mul (1 / 2)).const_add (1 / 2)).hasDerivWithinAt
        (s := Icc (0 : ℝ) 1))
  · intro s hs
    have hd := (hasFDerivAt_id (𝕜 := ℝ) (curve s)).const_sub (3 / 2)
    refine ⟨by unfold H curve; linarith [hs.2], box_min.1, hd.differentiableAt, ?_⟩
    unfold H
    erw [hd.fderiv]
    norm_num [curve]
    linarith [hs.2]
  · rw [show curve 0 = 1 / 2 by norm_num [curve]]
    exact ⟨_, complete (.inl rfl)⟩
  · exact impossible (by norm_num [curve])


/-- The physical metric reads the held command before the first update.
The equality at a switch uses the new command. -/
theorem physical_score {p t : ℝ} {n : ℕ} (hn : 1 < n)
    (hp : p = 1 / 2 ∧ t = 0 ∨ p = 3 / 4 ∧ t = 2 / 3 ∨ p = 1 ∧ t = 1) :
    (O.physical () p (trial p) n).Score (2 - t) := by
  have ht : t ∈ Icc (0 : ℝ) 1 := by
    rcases hp with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have val (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (hst : s ≤ t) :
      (O.physical () p (trial p) n).residual s = -1 + p * (2 - s) := by
    have hold : O.hold (trial p) s = 0 := by
      unfold Online.hold
      rcases hs.2.eq_or_lt with h | h
      · rw [h, show (1 : ℝ) = O.τ.tick 1 by simp, SampledData.Schedule.hold_tick]
        rcases hp with ⟨_, ht'⟩ | ⟨_, ht'⟩ | ⟨rfl, _⟩
        · -- Only p=1 uses the endpoint.
          exact False.elim (by linarith [hst])
        · exact False.elim (by linarith [hst])
        · norm_num [trial, path]
      · rw [O.τ.hold_eq _ (n := 0) (by simpa using And.intro hs.1 h)]
        simp [trial, path]
    simp only [Online.physical, tick, ite_eq_right (hs.2.trans_lt hn').ne, hold, row,
      add_zero]
    rw [show (trial p).x s = 2 - s by simp [trial, path, hs.2]]
  refine ⟨t, ⟨⟨⟨?_, by omega⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [tick, tick, Nat.cast_zero]
    exact ⟨ht.1, ht.2.trans hn'.le⟩
  · rw [val t ht le_rfl]
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  · rintro s ⟨⟨hs, _⟩, he⟩
    by_contra! h
    rw [tick, Nat.cast_zero] at hs
    rw [val s ⟨hs.1, h.le.trans ht.2⟩ h.le] at he
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  · change (trial p).x t = 2 - t
    simp [trial, path, ht.2]


example : Search.Balanced A 1 (fun _ ↦ 1 / 2) (fun _ ↦ 2) :=
  ⟨Nat.zero_lt_one, fun _ ↦ ⟨perfect_fit_fails.2.1, perfect_fit_fails.2.2.1⟩⟩

example : (search 1 zero_lt_one).UsesSecants A (fun _ : Unit ↦ 1)
    (fun _ ↦ 1 / 4) 1 (1 / 2, 2) := by
  refine ⟨⟨(), -4, secant⟩, fun _ ↦ .inl ?_⟩
  change Secant A _ _ _ (slope 1)
  simpa [slope] using secant

end
end ParameterSearchTests
