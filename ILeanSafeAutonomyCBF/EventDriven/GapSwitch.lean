module

public import ILeanSafeAutonomyCBF.EventDriven.GapContinuation
public import ILeanSafeAutonomyCBF.EventDriven.GapJump

set_option linter.style.header false

/-!
# Finite ACC executions with one-sided rates

Keep a single physical gap but index the rate by the hold. At the final
tick we test the right trace and the feasibility of re-solving there, without
assuming a further plant segment. The jump can be checked when it happens
or insured against beforehand using a bound on downward changes.
-/

@[expose] public noncomputable section

open Set SafeAutonomyCBF.SampledData

namespace SafeAutonomyCBF.EventDriven.Gap

/-- The closed force window is centered on the force actually applied.
The right-hand rate at a tick determines the new braking reserve. -/
structure JumpExecution (τ : Schedule) (Q : ℕ → Decision) (old radius : ℕ → ℝ)
    (x : ℕ → ℝ → Reading) (z : ℕ → ℝ × ℝ) (gap : ℝ → ℝ)
    (q : ℕ → ℝ → ℝ) (δ : ℕ → ℝ) (N : ℕ) : Prop where
  reserve : ∀ i ≤ N, ∃ C,
    (Q i).WindowReserve (old i) (radius i) (gap (τ.tick i)) (q i (τ.tick i)) C
  solve : ∀ i < N, ((Q i).limited (old i) (radius i)).IsFeasible →
    ((Q i).limited (old i) (radius i)).IsOptimal (z i)
  hold : ∀ i < N, ((Q i).limited (old i) (radius i)).IsOptimal (z i) →
    Follows (Q i).A (z i).1 (x i) (Icc (τ.tick i) (τ.tick (i + 1))) ∧
    Nonempty (HoldBudget (Q i).B (x i) (τ.tick i) (τ.tick (i + 1)) (old i) (radius i) (z i).1)
  physical : ∀ i < N, ∀ t ∈ Icc (τ.tick i) (τ.tick (i + 1)),
    (x i t).gap = gap t ∧ (Q i).A.rate (x i t) = q i t
  previous : ∀ i < N, old (i + 1) = (z i).1
  jump : ∀ i < N, q (i + 1) (τ.tick (i + 1)) = q i (τ.tick (i + 1)) + δ i

variable {τ : Schedule} {Q : ℕ → Decision} {old radius : ℕ → ℝ}
  {x : ℕ → ℝ → Reading} {z : ℕ → ℝ × ℝ} {gap r : ℝ → ℝ}
  {q : ℕ → ℝ → ℝ} {δ : ℕ → ℝ} {N : ℕ}

/-- Embed a shared-rate execution without changing its optimizers. -/
theorem LimitedExecution.no_jump (E : LimitedExecution τ Q old radius x z gap r N) :
    JumpExecution τ Q old radius x z gap (fun _ ↦ r) (fun _ ↦ 0) N :=
  ⟨E.reserve, E.solve, E.hold, E.physical, E.previous, fun _ _ ↦ (add_zero _).symm⟩

namespace JumpExecution

/-- At each switch the downward change is covered by the incoming layer. -/
def Admissible (τ : Schedule) (gap : ℝ → ℝ) (q : ℕ → ℝ → ℝ) (δ : ℕ → ℝ) (N : ℕ) : Prop :=
  ∀ i < N, -(q i (τ.tick (i + 1)) + gap (τ.tick (i + 1))) ≤ δ i

/-- Both traces are tested at a switch. The hold conclusion includes the
old right endpoint and the tick conclusion includes the new left endpoint. -/
structure Certified (τ : Schedule) (Q : ℕ → Decision) (old radius : ℕ → ℝ)
    (x : ℕ → ℝ → Reading) (z : ℕ → ℝ × ℝ) (gap : ℝ → ℝ)
    (q : ℕ → ℝ → ℝ) (N : ℕ) : Prop where
  tick : ∀ i ≤ N, 0 ≤ gap (τ.tick i) ∧ 0 ≤ q i (τ.tick i) + gap (τ.tick i)
  feasible : ∀ i ≤ N, ((Q i).limited (old i) (radius i)).IsFeasible ∧
    ((Q i).limited (old i) (radius i)).HasUniqueOptimum
  optimal : ∀ i < N, ((Q i).limited (old i) (radius i)).IsOptimal (z i)
  restart : ∀ i < N, |(z i).1 - old i| ≤ radius i ∧
    GapReset.Inside ((x i (τ.tick i)).r, (x i (τ.tick i)).d) (Q i).B.ν (Q i).B.μ
  segment : ∀ i < N, ∀ t ∈ Icc (τ.tick i) (τ.tick (i + 1)),
    0 ≤ gap t ∧ 0 ≤ q i t + gap t
  safe : ∀ t ∈ Icc (τ.tick 0) (τ.tick N), 0 ≤ gap t

variable (E : JumpExecution τ Q old radius x z gap q δ N)
  (hg : 0 ≤ gap (τ.tick 0)) (hp : 0 ≤ q 0 (τ.tick 0) + gap (τ.tick 0))

include E in
private theorem solve_at (i : ℕ) (hi : i < N) (h : 0 ≤ q i (τ.tick i) + gap (τ.tick i)) :
    ((Q i).limited (old i) (radius i)).IsOptimal (z i) := by
  obtain ⟨_, hr⟩ := E.reserve i hi.le
  exact E.solve i hi (hr.feasible h)

include E hg hp in
/-- Check jumps at the actual incoming endpoint. Neither optimality on
the old hold nor mere feasibility of a new force pays for a layer jump. -/
theorem recursive_iff :
    Certified τ Q old radius x z gap q N ↔ Admissible τ gap q δ N := by
  constructor
  · intro C i hi
    exact (layer_jump_iff (E.jump i hi)).mp (C.tick (i + 1) hi).2
  intro jumps
  let S := fun i t ↦ 0 ≤ gap t ∧ 0 ≤ q i t + gap t
  have step (i) (hi : i < N) (h : S i (τ.tick i)) :
      ∀ t ∈ Icc (τ.tick i) (τ.tick (i + 1)), S i t := by
    have ho := E.solve_at i hi h.2
    obtain ⟨run, ⟨H⟩⟩ := E.hold i hi ho
    have hl := E.physical i hi _ (left_mem_Icc.mpr (τ.strict i.lt_succ_self).le)
    intro t ht
    have hs := (Decision.limited_safe_hold ho.1 H run (by rw [hl.1]; exact h.1)
      (by rw [hl.1, hl.2]; exact h.2)).2 t ht
    rw [(E.physical i hi t ht).1, (E.physical i hi t ht).2] at hs
    exact hs
  have tick (i) (hi : i ≤ N) : S i (τ.tick i) := by
    induction i with
    | zero => exact ⟨hg, hp⟩
    | succ i ih =>
      have hend := step i hi (ih (Nat.le_of_succ_le hi)) _
        (right_mem_Icc.mpr (τ.strict i.lt_succ_self).le)
      exact ⟨hend.1, (layer_jump_iff (E.jump i hi)).mpr (jumps i hi)⟩
  have segment (i) (hi : i < N) := step i hi (tick i hi.le)
  have opt (i) (hi : i < N) := E.solve_at i hi (tick i hi.le).2
  refine ⟨tick, ?_, opt, ?_, segment, ?_⟩
  · intro i hi
    obtain ⟨_, hr⟩ := E.reserve i hi
    have hf := hr.feasible (tick i hi).2
    exact ⟨hf, ((Q i).limited_unique_iff _ _).mpr hf⟩
  · intro i hi
    have hj := (((Q i).limited_feasible_iff _ _ _).mp (opt i hi).1).2
    obtain ⟨_, ⟨H⟩⟩ := E.hold i hi (opt i hi)
    exact ⟨hj, H.inside hj⟩
  · intro t ht
    cases N with
    | zero => rw [le_antisymm ht.2 ht.1]; exact hg
    | succ n =>
      obtain ⟨i, hi, ht'⟩ := τ.cover_prefix n ht
      exact (segment i (Nat.lt_succ_of_le hi) t ht').1

include E hg hp in
/-- An alternative certificate using only a lower bound on the jump and
the layer at the start of each hold. It does not need the incoming rate
at the end of a hold to decide how much downward change to allow. -/
theorem of_jump_bound (loss : ℕ → ℝ) (bound : ∀ i < N, -(loss i) ≤ δ i)
    (budget : ∀ i < N, loss i ≤ Real.exp (-(τ.tick (i + 1) - τ.tick i)) *
      (q i (τ.tick i) + gap (τ.tick i))) :
    Certified τ Q old radius x z gap q N := by
  apply (E.recursive_iff hg hp).mpr
  have next (i) (hi : i < N) (h : 0 ≤ q i (τ.tick i) + gap (τ.tick i)) :
      -(q i (τ.tick (i + 1)) + gap (τ.tick (i + 1))) ≤ δ i := by
    have ho := E.solve_at i hi h
    obtain ⟨run, ⟨H⟩⟩ := E.hold i hi ho
    obtain ⟨hf, hj⟩ := ((Q i).limited_feasible_iff _ _ _).mp ho.1
    have hab := (τ.strict i.lt_succ_self).le
    have hfloor := run.layer_floor hab (fun t ht ↦
      ((Q i).hard_iff.mp hf.1).2 _ ((H.guard hj).contains ht))
    have left := E.physical i hi _ (left_mem_Icc.mpr hab)
    have right := E.physical i hi _ (right_mem_Icc.mpr hab)
    rw [left.1, left.2, right.1, right.2] at hfloor
    exact (neg_le_neg ((budget i hi).trans hfloor)).trans (bound i hi)
  intro i hi
  induction i with
  | zero => exact next 0 hi hp
  | succ i ih =>
    have hlt := Nat.lt_of_succ_lt hi
    exact next _ hi ((layer_jump_iff (E.jump i hlt)).mpr (ih hlt))

end JumpExecution

end SafeAutonomyCBF.EventDriven.Gap
