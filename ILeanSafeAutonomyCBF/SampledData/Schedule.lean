module

public import ILeanSafeAutonomyCBF.Dynamics.Trajectory
public import ILeanSafeAutonomyCBF.Dynamics.ControlAffine

set_option linter.style.header false

/-! # Sampling times, zero-order holds and continuous joins

The input uses half-open intervals. The ODE uses each closed interval with
its own constant input, so its endpoint derivatives are one-sided. -/

@[expose] public noncomputable section

open Set Filter

namespace SafeAutonomyCBF.SampledData

/-- The first sample may occur at any real time. Divergence is a separate condition. -/
structure Schedule where
  tick : ℕ → ℝ
  strict : StrictMono tick

namespace Schedule

/-- Fixed positive sampling period with a specified starting time. -/
def periodic (a h : ℝ) (hh : 0 < h) : Schedule where
  tick n := a + (n : ℝ) * h
  strict := fun _ _ hmn ↦ add_lt_add_right (mul_lt_mul_of_pos_right
    (Nat.strictMono_cast hmn) hh) _

theorem periodic_tendsto (a h : ℝ) (hh : 0 < h) :
    Tendsto (periodic a h hh).tick atTop atTop := by
  have hmul : Tendsto (fun n : ℕ ↦ (n : ℝ) * h) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hh
  exact tendsto_atTop.2 fun b ↦ (hmul.eventually (eventually_ge_atTop (b - a))).mono
    fun _ hle ↦ sub_le_iff_le_add'.mp hle

variable (τ : Schedule)

/-- All requested times belong to closed execution intervals. -/
def Covers (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ∃ n, t ∈ Icc (τ.tick n) (τ.tick (n + 1))

/-- Active index. The fallback is arbitrary outside the executed half-open intervals.
Only use the resulting signal where the schedule covers the requested times. -/
def index (t : ℝ) : ℕ := by
  classical
  exact if h : ∃ n, t < τ.tick (n + 1) then Nat.find h else 0

/-- A switching time belongs to the new input interval. -/
theorem index_eq {n : ℕ} {t : ℝ} (ht : t ∈ Ico (τ.tick n) (τ.tick (n + 1))) :
    τ.index t = n := by
  classical
  have he : ∃ j, t < τ.tick (j + 1) := ⟨n, ht.2⟩
  rw [index, dite_eq_left he]
  exact le_antisymm (Nat.find_min' he ht.2) (le_of_not_gt fun h ↦
    (Nat.find_spec he).not_ge ((τ.strict.monotone (Nat.succ_le_of_lt h)).trans ht.1))

/-- Unbounded sampling times guarantee an active half-open interval at every later time. -/
theorem mem_active (hτ : Tendsto τ.tick atTop atTop) {t : ℝ} (ht : τ.tick 0 ≤ t) :
    t ∈ Ico (τ.tick (τ.index t)) (τ.tick (τ.index t + 1)) := by
  classical
  obtain ⟨m, hm⟩ := (hτ.eventually (eventually_gt_atTop t)).exists
  have he : ∃ j, t < τ.tick (j + 1) := ⟨m, hm.trans (τ.strict m.lt_succ_self)⟩
  rw [index, dite_eq_left he]
  refine ⟨?_, Nat.find_spec he⟩
  cases hn : Nat.find he with
  | zero => exact ht
  | succ n => exact le_of_not_gt (Nat.find_min he (hn.symm ▸ n.lt_succ_self))

theorem covers_of_tendsto (hτ : Tendsto τ.tick atTop atTop) :
    τ.Covers (Ici (τ.tick 0)) := by
  intro t ht
  exact ⟨τ.index t, Ico_subset_Icc_self (τ.mem_active hτ ht)⟩

/-- For an infinite sequence of finite holds, covering the ray is equivalent
to divergence. Strict monotonicity alone permits finite accumulation. -/
theorem covers_ray_iff : τ.Covers (Ici (τ.tick 0)) ↔ Tendsto τ.tick atTop atTop := by
  refine ⟨fun h ↦ tendsto_atTop.2 fun b ↦ ?_, τ.covers_of_tendsto⟩
  obtain ⟨n, hn⟩ := h (max b (τ.tick 0)) (le_max_right _ _)
  exact (eventually_ge_atTop (n + 1)).mono fun _ hi ↦
    ((le_max_left _ _).trans hn.2).trans (τ.strict.monotone hi)

variable {U E : Type*}

/-- The sampled command, held constant from one update until the next. -/
def hold (u : ℕ → U) (t : ℝ) : U := u (τ.index t)

theorem hold_eq (u : ℕ → U) {n : ℕ} {t : ℝ}
    (ht : t ∈ Ico (τ.tick n) (τ.tick (n + 1))) : τ.hold u t = u n :=
  congrArg u (τ.index_eq ht)

/-- A sample is applied immediately, even if it differs from the previous input. -/
theorem hold_tick (u : ℕ → U) (n : ℕ) : τ.hold u (τ.tick n) = u n :=
  τ.hold_eq u ⟨le_rfl, τ.strict n.lt_succ_self⟩

/-- Read the state on the active piece, including the new piece at a switch. -/
def stitch (x : ℕ → ℝ → E) (t : ℝ) : E := x (τ.index t) t

end Schedule

variable {E U : Type*}

/-- Commands are evaluated on the sampled state, not on the continuously evolving state. -/
def IsSampledFeedback (τ : Schedule) (k : ℝ × E → U) (x : ℕ → ℝ → E) (u : ℕ → U) : Prop :=
  ∀ n, u n = k (τ.tick n, x n (τ.tick n))

/-- The held signal uses the state at the last update, including at the update itself. -/
theorem IsSampledFeedback.hold_eq {τ : Schedule} {k : ℝ × E → U}
    {x : ℕ → ℝ → E} {u : ℕ → U} (hk : IsSampledFeedback τ k x u)
    {n : ℕ} {t : ℝ} (ht : t ∈ Ico (τ.tick n) (τ.tick (n + 1))) :
    τ.hold u t = k (τ.tick n, τ.stitch x (τ.tick n)) := by
  have h := τ.index_eq (n := n) ⟨le_rfl, τ.strict n.lt_succ_self⟩
  rw [τ.hold_eq u ht, hk n, Schedule.stitch, h]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One classical solution per segment with matching states at the common endpoint. -/
structure IsExecution (τ : Schedule) (F : ℕ → ℝ × E → E) (x : ℕ → ℝ → E) : Prop where
  solution : ∀ n, IsSolutionOn (F n) (x n) (Icc (τ.tick n) (τ.tick (n + 1)))
  join : ∀ n, x n (τ.tick (n + 1)) = x (n + 1) (τ.tick (n + 1))

variable [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- A legal input is frozen on each segment of the control-affine system. -/
structure IsHeldExecution (τ : Schedule) (S : ControlAffineSystem E U)
    (u : ℕ → U) (x : ℕ → ℝ → E) : Prop where
  inputs : ∀ n, u n ∈ S.inputs
  execution : IsExecution τ (fun n ↦ S.closedLoop (fun _ ↦ u n)) x

end SafeAutonomyCBF.SampledData
