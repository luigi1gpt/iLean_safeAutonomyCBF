module

public import ILeanSafeAutonomyCBF.EventDriven.Coverage
public import ILeanSafeAutonomyCBF.EventDriven.Safety

set_option linter.style.header false

@[expose] public noncomputable section

open Set SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.SampledData

namespace SafeAutonomyCBF.EventDriven

variable {E U ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]


/-- Local data after reset. The plant trace and its output are shared,
while the new command, model and bounds are checked afresh. The certificate
does not include safety of the initial state. -/
structure LowPiece (ι κ : Type*) [Fintype κ] (F : E → U → E) (g : E → ℝ)
    (x : ℝ → E) (a : ℝ) (T : Set ℝ) where
  y : ℝ → E
  A : ControlAffineSystem E U
  C : Cell E ι
  α : ℝ → ℝ
  dir : κ → U
  u : κ → ℝ
  R : Envelope κ
  j : ℝ
  D : Set E
  out : C.b = g
  bound : Bound C A α dir R j
  row : 0 ≤ Robust.robustRow j R.lo R.hi u
  zero : α 0 = 0
  center : C.center = y a
  degree : HasInputDegreeOn F C.b D 1
  plant : MapsTo x T D
  model : MapsTo y T C.X
  run : IsJointRunOn F A (fun _ ↦ command dir u) x y T
  velocity : ContinuousOn (fun t ↦ F (x t) (command dir u)) T
  inside : (observe C.c F A x y (command dir u) a C.w C.v C.s).Inside a

variable [Fintype κ] {F : E → U → E} {g : E → ℝ} {x : ℝ → E} {a b : ℝ}
  {T I : Set ℝ} {τ : Schedule} {N : ℕ}

def LowPiece.monitor (H : LowPiece ι κ F g x a T) : Monitor ι :=
  observe H.C.c F H.A x H.y (command H.dir H.u) a H.C.w H.C.v H.C.s

variable [Finite ι]

/-- On the closed segment the terminal inequality is evaluated with its own command. -/
theorem LowPiece.contact (H : LowPiece ι κ F g x a (Icc a b))
    (hit : FirstAfter H.monitor.Hit a b) (ha : 0 ≤ g (x a)) :
    ∀ t ∈ Icc a b, 0 ≤ g (x t) ∧ 0 ≤ rate F g (x t) (command H.dir H.u) + H.α (g (x t)) := by
  obtain ⟨hi, hw⟩ := Monitor.bounds_until_first (regular_observe H.run H.velocity) H.inside hit
  rw [← H.out] at ha
  simpa only [H.out] using H.bound.on_hold H.row H.zero H.center H.degree H.plant H.model ha
    H.run hw (fun t ht ↦ (hi t ht).2.1)

/-- A permanent hold uses one fixed model and command on the entire ray.
The proof restricts the given run to each finite requested horizon. -/
theorem LowPiece.forever (H : LowPiece ι κ F g x a (Ici a))
    (ha : 0 ≤ g (x a)) (hn : ∀ t ∈ Ioi a, ¬ H.monitor.Hit t) :
    ∀ t ∈ Ici a, 0 ≤ g (x t) := by
  intro t ht
  have sub : Icc a t ⊆ Ici a := Icc_subset_Ici_self
  have run : IsJointRunOn F H.A (fun _ ↦ command H.dir H.u) x H.y (Icc a t) :=
    ⟨fun s hs ↦ H.run.admissible s (sub hs),
     fun s hs ↦ (H.run.plant s (sub hs)).mono sub, fun s hs ↦ (H.run.model s (sub hs)).mono sub⟩
  rw [← H.out] at ha ⊢
  exact (H.bound.no_hit H.row H.zero H.center H.degree (H.plant.mono_left sub)
    (H.model.mono_left sub) ha run (H.velocity.mono sub) H.inside
    (fun s hs ↦ hn s hs.1) t ⟨ht, le_rfl⟩).1

/-- The first N events give a closed prefix. At N = 0 only the initial
value is read. No post-prefix model or controller is required. -/
theorem theorem71_prefix
    (pieces : ∀ n < N, ∃ H : LowPiece ι κ F g x (τ.tick n) (Icc (τ.tick n) (τ.tick (n + 1))),
      FirstAfter H.monitor.Hit (τ.tick n) (τ.tick (n + 1)))
    (ha : 0 ≤ g (x (τ.tick 0))) : ∀ t ∈ Icc (τ.tick 0) (τ.tick N), 0 ≤ g (x t) := by
  cases N with
  | zero => simpa
  | succ k =>
    refine through_prefix (τ := τ) (S := fun _ t ↦ 0 ≤ g (x t)) (N := k)
      ha ?_ (fun _ _ h ↦ h) (fun _ _ _ _ h ↦ h)
    intro i hi h0 t ht
    obtain ⟨H, hit⟩ := pieces i (Nat.lt_succ_of_le hi)
    exact (H.contact hit h0 t ht).1

/-- Conditional Theorem 7.1 for a sequence of genuine first contacts.
Only covered times are claimed, even if the clock accumulates. -/
theorem theorem71_multi
    (H : ∀ n, LowPiece ι κ F g x (τ.tick n) (Icc (τ.tick n) (τ.tick (n + 1))))
    (hit : ∀ n, FirstAfter (H n).monitor.Hit (τ.tick n) (τ.tick (n + 1)))
    (ha : 0 ≤ g (x (τ.tick 0))) (cov : τ.Covers I) : ∀ t ∈ I, 0 ≤ g (x t) :=
  through_cover (S := fun _ t ↦ 0 ≤ g (x t)) ha
    (fun n h0 t ht ↦ ((H n).contact (hit n) h0 t ht).1)
    (fun _ h ↦ h) (fun _ _ _ h ↦ h) cov

/-- N genuine events followed by a single permanent command, including N = 0. -/
theorem theorem71_tail
    (pieces : ∀ n < N, ∃ H : LowPiece ι κ F g x (τ.tick n) (Icc (τ.tick n) (τ.tick (n + 1))),
      FirstAfter H.monitor.Hit (τ.tick n) (τ.tick (n + 1)))
    (ha : 0 ≤ g (x (τ.tick 0))) (last : LowPiece ι κ F g x (τ.tick N) (Ici (τ.tick N)))
    (hn : ∀ t ∈ Ioi (τ.tick N), ¬ last.monitor.Hit t) : ∀ t ∈ Ici (τ.tick 0), 0 ≤ g (x t) := by
  have pre := theorem71_prefix (τ := τ) (N := N) pieces ha
  exact through_tail pre (last.forever (pre _ ⟨τ.strict.monotone (Nat.zero_le N), le_rfl⟩) hn)

end SafeAutonomyCBF.EventDriven
