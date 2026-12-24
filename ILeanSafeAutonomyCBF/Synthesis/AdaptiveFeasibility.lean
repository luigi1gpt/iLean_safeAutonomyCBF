module

public import ILeanSafeAutonomyCBF.Synthesis.AdaptiveQP

set_option linter.style.header false

/-! # Conditional recursive feasibility for Theorem 6.3

The physical horizon concerns an existential prefix from the original
state. The recursion concerns every actually reachable optimal successor.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.PACBF

/-- Last feasible physical prefix within a prescribed experiment. A
supremum without a feasible endpoint does not satisfy this predicate. -/
def LastPrefix (physical : ℝ → Prop) (T last : ℝ) : Prop :=
  IsGreatest {t ∈ Icc 0 T | physical t} last

/-- First activation on a common time domain. -/
def FirstActive (active : ℝ → Prop) (t : ℝ) : Prop :=
  IsLeast {s | 0 ≤ s ∧ active s} t

/-- The target ordering in Remark 6.3 needs an activation comparison on
the two runs. It suffices to check the smaller target at the larger one's
first hit. -/
theorem FirstActive.le_of_active {a b : ℝ → Prop} {s t : ℝ}
    (ha : FirstActive a s) (hb : FirstActive b t) (h : a t) : s ≤ t :=
  ha.2 ⟨hb.1.1, h⟩

namespace Program

variable {X Y : Type*} {n : ℕ} (Q : ℕ → Y → Program X n)
  (step : ℕ → Y → Choice X n → Y → Prop)

/-- N transitions and N+1 feasible nodes. Every minimizer must admit a
transition and *every* such successor must pass the remaining checks. -/
def Recursive : ℕ → ℕ → Y → Prop
  | 0, k, y => (Q k y).IsFeasible
  | N + 1, k, y => (∃ z, (Q k y).IsOptimal z) ∧
      ∀ z, (Q k y).IsOptimal z → (∃ y', step k y z y') ∧
        ∀ y', step k y z y' → Recursive N (k + 1) y'

/-- Finite-horizon repair of Theorem 6.3. K may depend on absolute time.
There is no optimization or transition premise at the terminal node. -/
theorem recursive_of_invariant (K : ℕ → Set Y) {T : ℕ}
    (hard : ∀ k ≤ T, ∀ y ∈ K k, (Q k y).HardWitness)
    (opt : ∀ k < T, ∀ y ∈ K k, (Q k y).IsFeasible → ∃ z, (Q k y).IsOptimal z)
    (run : ∀ k < T, ∀ y ∈ K k, ∀ z, (Q k y).IsOptimal z → ∃ y', step k y z y')
    (closed : ∀ k < T, ∀ y ∈ K k, ∀ z, (Q k y).IsOptimal z →
      ∀ y', step k y z y' → y' ∈ K (k + 1))
    {N k : ℕ} {y : Y} (ht : k + N ≤ T) (hy : y ∈ K k) :
    Recursive Q step N k y := by
  induction N generalizing k y with
  | zero => exact (Q k y).isFeasible_iff.mpr (hard k ht y hy)
  | succ N ih =>
    have hk : k < T := by omega
    rw [Recursive]
    refine ⟨opt k hk y hy ((Q k y).isFeasible_iff.mpr (hard k hk.le y hy)), ?_⟩
    intro z hz
    exact ⟨run k hk y hy z hz, fun y' h ↦
      ih (by omega : k + 1 + N ≤ T) (closed k hk y hy z hz y' h)⟩

/-- A single optimal branch reaching an infeasible node refutes the
universal recursion, even if another optimal branch works. -/
theorem not_recursive_one {k : ℕ} {y y' : Y} {z : Choice X n}
    (hz : (Q k y).IsOptimal z) (hs : step k y z y') (hf : ¬(Q (k + 1) y').IsFeasible) :
    ¬ Recursive Q step 1 k y := fun h ↦ hf ((h.2 z hz).2 y' hs)

end Program

variable {E U Z V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {S : ControlAffineSystem E U} {A : ControlAffineSystem Z V} {D : Data E Z}

/-- Concrete one-step test for the invariant-set hypothesis. The optimizer
is held constant. The CLF and normalization need not hold between ticks.
Only actual solutions are covered, and physical bounds may move. -/
theorem IsPACBFWith.held_successor {a d : ℝ} (h : IsPACBFWith S A D (value S A D) a)
    (hreg : Regular S A D) (hs : Signs D) (had : a < d)
    {y : ℝ → E × Z} {z : Choice (U × V) (D.m - 1)}
    {box : ℝ → Set U} {soft : V → Fin (D.m - 1) → ℝ}
    {cost : Choice (U × V) (D.m - 1) → ℝ}
    (ha : y a ∈ safe S A D a)
    (hz : (atPoint S A D a (y a) (box a) soft cost).Feasible z)
    (hx : IsSolutionOn ((joint S A).closedLoop (fun _ ↦ z.1)) y (Icc a d))
    (hu : ∀ t ∈ Ico a d, z.1 ∈ inputs S A D (value S A D) t (y t) z.2.1 ∧
      z.1.1 ∈ box t)
    (hc : IsClosed {t ∈ Icc a d | z.1 ∈ inputs S A D (value S A D) t (y t) z.2.1 ∧
      z.1.1 ∈ box t})
    (nextSoft : V → Fin (D.m - 1) → ℝ) (nextCost : Choice (U × V) (D.m - 1) → ℝ) :
    (∀ t ∈ Icc a d, y t ∈ safe S A D t ∧ z.1.1 ∈ box t) ∧
      (atPoint S A D d (y d) (box d) nextSoft nextCost).IsFeasible := by
  have hall := closure_minimal (s := Ico a d) (t := {t ∈ Icc a d |
    z.1 ∈ inputs S A D (value S A D) t (y t) z.2.1 ∧ z.1.1 ∈ box t}) (by
      intro t ht
      exact ⟨Ico_subset_Icc_self ht, hu t ht⟩) hc
  rw [closure_Ico had.ne] at hall
  have hm := h.mem_on (r := fun _ ↦ z.2.1) hreg hs hx ha
    (fun _ _ ↦ hz.2.1) (fun _ ht ↦ (hall ht).2.1)
  have hd := (hall (right_mem_Icc.mpr had.le)).2
  refine ⟨fun t ht ↦ ⟨hm t ht, (hall ht).2.2⟩, (z.1, z.2.1, nextSoft z.1.2), ?_⟩
  rw [atPoint_feasible_iff]
  exact ⟨hd.1, hd.2, hz.2.1, fun _ ↦ le_rfl⟩

end SafeAutonomyCBF.PACBF
