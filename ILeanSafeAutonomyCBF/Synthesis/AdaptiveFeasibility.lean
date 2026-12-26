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

/-- One hold with auxiliary certificates and no main supremum hypothesis.
The executed control pair and terminal weight remain fixed. -/
theorem Regular.safe_hold {a d : ℝ} (hreg : Regular S A D) (hm : 0 < D.m)
    (haux : ∀ j, j + 1 < D.m →
      A.IsHOCBFWith (D.p j ∘ Prod.snd) (D.β j) (D.m - (j + 1)) a)
    (hs : Signs D) (had : a < d)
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
  have hsafe := hreg.safe_on_of_le (r := fun _ ↦ z.2.1) hm haux hs hx ha
    (fun _ _ ↦ hz.2.1) (fun _ ht ↦ (hall ht).2.1) (fun _ _ ↦ le_rfl)
  have hd := (hall (right_mem_Icc.mpr had.le)).2
  refine ⟨fun t ht ↦ ⟨hsafe t ht, (hall ht).2.2⟩, (z.1, z.2.1, nextSoft z.1.2), ?_⟩
  rw [atPoint_feasible_iff]
  exact ⟨hd.1, hd.2, hz.2.1, fun _ ↦ le_rfl⟩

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
      (atPoint S A D d (y d) (box d) nextSoft nextCost).IsFeasible :=
  hreg.safe_hold h.degree.pos h.aux hs had ha hz hx hu hc nextSoft nextCost

/-- First hit on a sampling grid. No assertion about intermediate times. -/
def FirstSampleActive (active : ℕ → Prop) (k : ℕ) : Prop :=
  IsLeast {j | active j} k

theorem firstSampleActive_iff {active : ℕ → Prop} {k : ℕ} :
    FirstSampleActive active k ↔ active k ∧ ∀ j < k, ¬active j := by
  constructor
  · exact fun h ↦ ⟨h.1, fun j hj ha ↦ hj.not_ge (h.2 ha)⟩
  · exact fun h ↦ ⟨h.1, fun j hj ↦ le_of_not_gt fun hlt ↦ h.2 j hlt hj⟩

/-- Embed the sampled event into real time, retaining the grid restriction. -/
theorem FirstSampleActive.firstActive {active : ℕ → Prop} {k : ℕ}
    (h : FirstSampleActive active k) {τ : ℕ → ℝ} (hτ : Monotone τ) (h₀ : 0 ≤ τ 0) :
    FirstActive (fun t ↦ ∃ j, τ j = t ∧ active j) (τ k) := by
  refine ⟨⟨h₀.trans (hτ (Nat.zero_le _)), k, rfl, h.1⟩, ?_⟩
  rintro _ ⟨_, j, rfl, hj⟩
  exact hτ (h.2 hj)

namespace Program

variable {X Y : Type*} {n : ℕ} (P : Program X n)

/-- Literal supremum reading at the chosen terminal weight. B is the
decision set used in the certificate, which can be larger than the
current domain. Auxiliary equalities still use the executed decision. -/
def SupActive (B : Set X) (aux : X → Fin n → ℝ) (z : Choice X n) : Prop :=
  P.Feasible z ∧
    (⨆ w : B, ((P.offset w + z.2.1 * P.slope : ℝ) : EReal)) = 0 ∧
    ∀ i, aux z.1 i = 0

/-- Exact extra condition beyond executed equality: no strictly positive
competing row at this weight. No compactness or maximizer hypothesis. -/
theorem supActive_iff {B : Set X} (hb : P.domain ⊆ B)
    (aux : X → Fin n → ℝ) (z : Choice X n) :
    P.SupActive B aux z ↔
      P.Active aux z ∧ ∀ w ∈ B, P.offset w + z.2.1 * P.slope ≤ 0 := by
  constructor
  · rintro ⟨hf, hsup, ha⟩
    have hall : ∀ w ∈ B, P.offset w + z.2.1 * P.slope ≤ 0 := by
      intro w hw
      apply EReal.coe_nonpos.mp
      exact (le_iSup (fun v : B ↦ ((P.offset v + z.2.1 * P.slope : ℝ) : EReal))
        ⟨w, hw⟩).trans hsup.le
    exact ⟨⟨hf, le_antisymm (hall z.1 (hb hf.1)) hf.2.2.1, ha⟩, hall⟩
  · rintro ⟨⟨hf, heq, ha⟩, hall⟩
    refine ⟨hf, le_antisymm (iSup_le fun w ↦ EReal.coe_nonpos.mpr (hall _ w.property)) ?_, ha⟩
    have h := le_iSup (fun v : B ↦ ((P.offset v + z.2.1 * P.slope : ℝ) : EReal))
      (⟨z.1, hb hf.1⟩ : B)
    simpa only [heq, EReal.coe_zero] using h

theorem SupActive.active {P : Program X n} {B : Set X} {aux : X → Fin n → ℝ}
    {z : Choice X n} (h : P.SupActive B aux z) (hb : P.domain ⊆ B) : P.Active aux z :=
  ((P.supActive_iff hb aux z).mp h).1

variable (Q : ℕ → Y → Program X n) (step : ℕ → Y → Choice X n → Y → Prop)

/-- A feasible terminal weight and new soft slacks can be selected at the
successor exactly under the hard-witness test. A missing transition fails. -/
theorem recursive_one_iff {k : ℕ} {y : Y} :
    Recursive Q step 1 k y ↔
      (∃ z, (Q k y).IsOptimal z) ∧ ∀ z, (Q k y).IsOptimal z →
        (∃ y', step k y z y') ∧ ∀ y', step k y z y' → (Q (k + 1) y').HardWitness := by
  simp only [Recursive, isFeasible_iff]

/-- A state family may depend on the absolute index and the horizon.
No optimizer is required at the terminal node. -/
structure InvariantThrough (K : ℕ → Set Y) (T : ℕ) : Prop where
  hard : ∀ k ≤ T, ∀ y ∈ K k, (Q k y).HardWitness
  opt : ∀ k < T, ∀ y ∈ K k, ∃ z, (Q k y).IsOptimal z
  run : ∀ k < T, ∀ y ∈ K k, ∀ z, (Q k y).IsOptimal z → ∃ y', step k y z y'
  closed : ∀ k < T, ∀ y ∈ K k, ∀ z, (Q k y).IsOptimal z →
    ∀ y', step k y z y' → y' ∈ K (k + 1)

/-- Finite-horizon converse to the invariant-family construction. The
largest admissible family is obtained by counting down to the fixed end. -/
theorem recursive_iff_exists_invariant {N k : ℕ} {y : Y} :
    Recursive Q step N k y ↔ ∃ K : ℕ → Set Y, y ∈ K k ∧ InvariantThrough Q step K (k + N) := by
  constructor
  · intro h
    let T := k + N
    let K : ℕ → Set Y := fun j ↦ {x | Recursive Q step (T - j) j x}
    have next (j : ℕ) (hj : j < T) (x : Y) (hx : x ∈ K j) :
        (∃ z, (Q j x).IsOptimal z) ∧ ∀ z, (Q j x).IsOptimal z →
          (∃ x', step j x z x') ∧ ∀ x', step j x z x' → x' ∈ K (j + 1) := by
      change Recursive Q step (T - j) j x at hx
      rw [show T - j = T - (j + 1) + 1 by omega, Recursive] at hx
      exact hx
    refine ⟨K, ?_, ?_⟩
    · change Recursive Q step (k + N - k) k y
      simpa using h
    refine ⟨?_, fun j hj x hx ↦ (next j hj x hx).1,
      fun j hj x hx z hz ↦ ((next j hj x hx).2 z hz).1,
      fun j hj x hx z hz ↦ ((next j hj x hx).2 z hz).2⟩
    intro j hj x hx
    apply (Q j x).isFeasible_iff.mp
    rcases lt_or_eq_of_le hj with hlt | heq
    · obtain ⟨z, hz⟩ := (next j hlt x hx).1
      exact ⟨z, hz.1⟩
    · change Recursive Q step (T - j) j x at hx
      rw [show T - j = 0 by change j = T at heq; omega, Recursive] at hx
      exact hx
  · rintro ⟨K, hy, h⟩
    exact recursive_of_invariant Q step K h.hard
      (fun j hj x hx _ ↦ h.opt j hj x hx) h.run h.closed le_rfl hy

end Program

/-- Connect the actual program with (6.12) on the original decision set.
Equality of the rows is required for every candidate at this state and weight. -/
theorem supActive_atPoint_iff (S : ControlAffineSystem E U) (A : ControlAffineSystem Z V)
    (D : Data E Z) (t : ℝ) (y : E × Z) (box : Set U)
    (soft : V → Fin (D.m - 1) → ℝ) (cost : Choice (U × V) (D.m - 1) → ℝ)
    (aux : U × V → Fin (D.m - 1) → ℝ) (z : Choice (U × V) (D.m - 1))
    (O : E × Z → ℝ) (he : ∀ w, printed S A D O y z.2.1 w = value S A D y z.2.1 w) :
    (atPoint S A D t y box soft cost).SupActive (decisions S A D t y.2) aux z ↔
      (atPoint S A D t y box soft cost).Active aux z ∧
        (⨆ w : decisions S A D t y.2, (printed S A D O y z.2.1 w : EReal)) = 0 := by
  let P := atPoint S A D t y box soft cost
  have eq : (⨆ w : decisions S A D t y.2, (printed S A D O y z.2.1 w : EReal)) =
      ⨆ w : decisions S A D t y.2, ((P.offset w + z.2.1 * P.slope : ℝ) : EReal) := by
    apply iSup_congr
    intro w
    rw [he]
    simp only [P, atPoint, value, zero_mul, add_zero]
  rw [eq]
  exact ⟨fun h ↦ ⟨h.active (fun _ hw ↦ hw.1), h.2.1⟩,
    fun h ↦ ⟨h.1.1, h.2, h.1.2.2⟩⟩

/-- Each actual zero-order hold starts at x. The definition imposes no
safety or feasibility condition on its interior or its endpoint. -/
def IsHold (S : ControlAffineSystem E U) (A : ControlAffineSystem Z V)
    (a d : ℝ) (x : E × Z) (w : U × V) (p : ℝ → E × Z) : Prop :=
  p a = x ∧ IsSolutionOn ((joint S A).closedLoop (fun _ ↦ w)) p (Icc a d)

/-- Successor relation for sampled programs. Do not filter out unsafe runs. -/
def holdStep (S : ControlAffineSystem E U) (A : ControlAffineSystem Z V)
    (τ : ℕ → ℝ) {n : ℕ} (k : ℕ) (x : E × Z) (z : Choice (U × V) n) (x' : E × Z) : Prop :=
  ∃ p, IsHold S A (τ k) (τ (k + 1)) x z.1 p ∧ p (τ (k + 1)) = x'

/-- From actual execution to recursive feasibility. Recheck the hard rows
on [a,d), with a closed passing set on [a,d]. There is no assumption on
the next QP or the main supremum. Re-select the soft slacks at the endpoint. -/
theorem Design.recursive_of_holds {ι : Type*} (B : Design E Z U ι D)
    {τ : ℕ → ℝ} (ht : StrictMono τ) {T : ℕ}
    (hreg : Regular B.plant B.aux D) (hs : Signs D)
    (haux : ∀ k < T, ∀ j, j + 1 < D.m →
      B.aux.IsHOCBFWith (D.p j ∘ Prod.snd) (D.β j) (D.m - (j + 1)) (τ k))
    (opt : ∀ k < T, ∀ x ∈ safe B.plant B.aux D (τ k),
      (B.point (τ k) x).IsFeasible → ∃ z, (B.point (τ k) x).IsOptimal z)
    (run : ∀ k < T, ∀ x ∈ safe B.plant B.aux D (τ k), ∀ z,
      (B.point (τ k) x).IsOptimal z → ∃ p, IsHold B.plant B.aux (τ k) (τ (k + 1)) x z.1 p)
    (exec : ∀ k < T, ∀ x ∈ safe B.plant B.aux D (τ k), ∀ z,
      (B.point (τ k) x).IsOptimal z → ∀ p, IsHold B.plant B.aux (τ k) (τ (k + 1)) x z.1 p →
        let ok := fun t ↦ z.1 ∈ inputs B.plant B.aux D (value B.plant B.aux D) t (p t) z.2.1 ∧
          z.1.1 ∈ (B.bounds.atTime t).inputs
        (∀ t ∈ Ico (τ k) (τ (k + 1)), ok t) ∧
          IsClosed {t ∈ Icc (τ k) (τ (k + 1)) | ok t})
    {N k : ℕ} {x : E × Z} (hk : k + N ≤ T)
    (hx : x ∈ safe B.plant B.aux D (τ k)) (hf : (B.point (τ k) x).IsFeasible) :
    Program.Recursive (fun j ↦ B.point (τ j)) (holdStep B.plant B.aux τ) N k x := by
  let K := fun j ↦ {y | y ∈ safe B.plant B.aux D (τ j) ∧ (B.point (τ j) y).IsFeasible}
  refine Program.recursive_of_invariant _ _ K (T := T)
    (fun j _ y hy ↦ (B.point (τ j) y).isFeasible_iff.mp hy.2)
    (fun j hj y hy ↦ opt j hj y hy.1) ?_ ?_ hk ⟨hx, hf⟩
  · intro j hj y hy z hz
    obtain ⟨p, hp⟩ := run j hj y hy.1 z hz
    exact ⟨_, p, hp, rfl⟩
  · rintro j hj y hy z hz _ ⟨p, hp, rfl⟩
    obtain ⟨hu, hc⟩ := exec j hj y hy.1 z hz p hp
    have hy₀ := hy.1
    have hz₀ := hz.1
    rw [← hp.1] at hy₀ hz₀
    have hh := hreg.safe_hold B.order (haux j hj) hs (ht (Nat.lt_succ_self j))
      (box := fun t ↦ (B.bounds.atTime t).inputs) hy₀ hz₀ hp.2 hu hc
      (fun ν i ↦ B.aux.clfValue (trackingCLF (B.error i)) (B.rate i) (p (τ (j + 1))).2 ν)
      (fun w ↦ B.objective.normalized w.1.1 w.1.2 w.2.2 w.2.1)
    exact ⟨(hh.1 _ (right_mem_Icc.mpr (ht (Nat.lt_succ_self j)).le)).1, hh.2⟩

end SafeAutonomyCBF.PACBF
