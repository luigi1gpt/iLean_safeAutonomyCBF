module

public import ILeanSafeAutonomyCBF.Adaptive.RobustGap
public import ILeanSafeAutonomyCBF.Synthesis.AdaptiveQP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-! # Feasible decisions before the disturbance and safety on each hold

The force interval can be the current one or an interval tightened over
the entire hold. The scalar auxiliary decision has no upper limit.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.PACBF

namespace RobustGap

variable {n : ℕ} (ρ σ b s p lo hi : ℝ) (acc : ℝ → ℝ)
  (soft : ℝ × ℝ → Fin n → ℝ) (cost : Choice (ℝ × ℝ) n → ℝ)

/-- The two scalar decisions are force and derivative of the first penalty.
All soft constraints, including speed tracking, have independent free slacks. -/
def program : Program (ℝ × ℝ) n where
  domain := {w | w.1 ∈ Icc lo hi ∧ 0 ≤ w.2 + p}
  offset := fun w ↦ row ρ σ b s p (acc w.1) w.2 0
  slope := level ρ b s p
  soft := soft
  cost := cost

theorem feasible_iff (z : Choice (ℝ × ℝ) n) :
    (program ρ σ b s p lo hi acc soft cost).Feasible z ↔
      z.1.1 ∈ Icc lo hi ∧ 0 ≤ z.1.2 + p ∧ 0 ≤ z.2.1 ∧
      0 ≤ row ρ σ b s p (acc z.1.1) z.1.2 z.2.1 ∧
      ∀ i, soft z.1 i ≤ z.2.2 i := by
  simp [program, Program.Feasible, row, and_assoc]

/-- A positive gap lets ν grow, a positive tightened level lets r grow.
When neither applies, the lower endpoint and ν = -p maximize the residual. -/
theorem isFeasible_iff (hacc : Monotone acc) :
    (program ρ σ b s p lo hi acc soft cost).IsFeasible ↔
      lo ≤ hi ∧ (0 < b ∨ 0 < level ρ b s p ∨ 0 ≤ row ρ σ b s p (acc lo) (-p) 0) := by
  rw [Program.isFeasible_iff]
  constructor
  · rintro ⟨⟨u, ν⟩, ⟨⟨hl, hh⟩, hν⟩, hm⟩
    refine ⟨hl.trans hh, ?_⟩
    rcases hm with hm | hm
    · by_cases hb : 0 < b
      · exact Or.inl hb
      right
      right
      change 0 ≤ row ρ σ b s p (acc u) ν 0 at hm
      change 0 ≤ ν + p at hν
      have hu : acc lo ≤ acc u := hacc hl
      have h := mul_nonpos_of_nonneg_of_nonpos hν (le_of_not_gt hb)
      unfold row at hm ⊢
      linarith
    · exact Or.inr (Or.inl hm)
  · rintro ⟨hbox, h⟩
    have hu := left_mem_Icc.mpr hbox
    rcases h with hb | hr | hm
    · let c := row ρ σ b s p (acc lo) (-p) 0
      let t := max 0 (-c / b)
      have ht : 0 ≤ t := le_max_left _ _
      have he : -c ≤ t * b := (div_le_iff₀ hb).mp (le_max_right _ _)
      refine ⟨(lo, -p + t), ⟨hu, ?_⟩, Or.inl ?_⟩
      · change 0 ≤ -p + t + p
        linarith
      · change 0 ≤ row ρ σ b s p (acc lo) (-p + t) 0
        unfold c row at he
        unfold row
        linarith
    · exact ⟨(lo, -p), ⟨hu, (neg_add_cancel p).ge⟩, Or.inr hr⟩
    · exact ⟨(lo, -p), ⟨hu, (neg_add_cancel p).ge⟩, Or.inl hm⟩

end RobustGap

namespace Program

variable {X Y Ω : Type*} {n : ℕ} (Q : ℕ → Y → Program X n)
  (policy : ℕ → Y → Choice X n)
  (flow : ℕ → Y → Choice X n → Ω → (ℝ → Y) → Prop)
  (good : ℕ → Choice X n → ℝ → Y → Prop) (Δ : ℝ)

/-- A causal policy, chosen before each disturbance. The terminal node
must still be feasible. Each disturbance admits a physical segment, and
every such segment must be safe and allow continuation. -/
def RobustRun : ℕ → ℕ → Y → Prop
  | 0, k, y => (Q k y).IsFeasible
  | N + 1, k, y =>
    let z := policy k y
    (Q k y).Feasible z ∧ ∀ ω, (∃ f, flow k y z ω f) ∧
      ∀ f, flow k y z ω f → f 0 = y ∧ (∀ t ∈ Icc 0 Δ, good k z t (f t)) ∧
        RobustRun N (k + 1) (f Δ)

/-- A tube of states can depend on the absolute sample index. Unlike
universal optimal recursion this theorem concerns the displayed policy. -/
theorem robustRun_of_tube (K : ℕ → Set Y)
    (choose : ∀ k y, y ∈ K k → (Q k y).Feasible (policy k y))
    (run : ∀ k y, y ∈ K k → ∀ ω, ∃ f, flow k y (policy k y) ω f)
    (guarded : ∀ k y, y ∈ K k → ∀ ω f, flow k y (policy k y) ω f →
      f 0 = y ∧ (∀ t ∈ Icc 0 Δ, good k (policy k y) t (f t)) ∧ f Δ ∈ K (k + 1))
    (N : ℕ) {k : ℕ} {y : Y} (hy : y ∈ K k) :
    RobustRun Q policy flow good Δ N k y := by
  induction N generalizing k y with
  | zero => exact ⟨_, choose _ _ hy⟩
  | succ N ih =>
    refine ⟨choose _ _ hy, fun ω ↦ ⟨run _ _ hy ω, fun f hf ↦ ?_⟩⟩
    obtain ⟨h₀, hsafe, hend⟩ := guarded _ _ hy ω f hf
    exact ⟨h₀, hsafe, ih hend⟩

/-- Extract a stitched sequence of local trajectories against any prescribed
disturbance word. Both sample states and the last decision are witnessed. -/
theorem RobustRun.paths {N k : ℕ} {y : Y}
    (h : RobustRun Q policy flow good Δ N k y) (ω : ℕ → Ω) :
    ∃ (x : ℕ → Y) (path : ℕ → ℝ → Y), x 0 = y ∧
      (∀ i < N, let z := policy (k + i) (x i)
        (Q (k + i) (x i)).Feasible z ∧ flow (k + i) (x i) z (ω i) (path i) ∧
        path i 0 = x i ∧ path i Δ = x (i + 1) ∧
        ∀ t ∈ Icc 0 Δ, good (k + i) z t (path i t)) ∧
      (Q (k + N) (x N)).IsFeasible := by
  induction N generalizing k y ω with
  | zero => exact ⟨fun _ ↦ y, fun _ _ ↦ y, rfl, by simp, h⟩
  | succ N ih =>
    obtain ⟨f, hf⟩ := (h.2 (ω 0)).1
    obtain ⟨h₀, hg, hn⟩ := (h.2 (ω 0)).2 f hf
    obtain ⟨x, path, hx, hs, he⟩ := ih hn (fun i ↦ ω (i + 1))
    refine ⟨fun i ↦ Nat.casesOn i y x, fun i ↦ Nat.casesOn i f path, rfl, ?_, ?_⟩
    · rintro (_ | i) hi
      · exact ⟨h.1, hf, h₀, hx.symm, hg⟩
      · rw [show k + i.succ = k + 1 + i by omega]
        exact hs i (by omega)
    · rw [show k + N.succ = k + 1 + N by omega]
      exact he

end Program

end SafeAutonomyCBF.PACBF
