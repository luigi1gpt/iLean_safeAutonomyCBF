module

public import ILeanSafeAutonomyCBF.Dynamics.Trajectory
import Mathlib.Order.Interval.Set.LinearOrder
import Mathlib.Topology.Order.Basic
import Mathlib.Algebra.Order.Archimedean.Basic

set_option linter.style.header false

/-!
# Existence and continuation at a specified time

A ray starting from the same state need not agree with a given finite
solution. To retain that prefix, restart at its actual terminal state.
Uniformly long local steps suffice for global existence, without uniqueness.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace SafeAutonomyCBF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At least one solution from state z at time a on the whole forward ray. -/
def HasSolutionFrom (F : ℝ × E → E) (a : ℝ) (z : E) : Prop :=
  ∃ x, IsSolutionFrom F x a ∧ x a = z

/-- Existence for every initial state at this particular start time. -/
def IsForwardCompleteFrom (F : ℝ × E → E) (a : ℝ) : Prop :=
  ∀ z : E, HasSolutionFrom F a z

variable {F : ℝ × E → E} {a d δ : ℝ} {x y : ℝ → E}

theorem isForwardCompleteFrom_zero_iff :
    IsForwardCompleteFrom F 0 ↔ IsForwardComplete F := Iff.rfl

/-- One fixed trajectory must solve the equation on every finite prefix. -/
theorem isSolutionFrom_iff_forall_on :
    IsSolutionFrom F x a ↔ ∀ d ≥ a, IsSolutionOn F x (Icc a d) := by
  constructor
  · exact fun h _ _ ↦ IsSolutionOn.mono (T := Ici a) h Icc_subset_Ici_self
  · intro h t ht
    obtain ⟨d, hd⟩ := exists_gt t
    apply (h d (le_trans ht hd.le) t ⟨ht, hd.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd)]
      with s hs hsd
    exact ⟨hs, le_of_lt hsd⟩

/-- Paste two solutions of the same field that agree on the overlap of
closed domains. The derivative on the overlap has the same value on both sides. -/
theorem IsSolutionOn.exists_union {A B : Set ℝ} (hx : IsSolutionOn F x A)
    (hy : IsSolutionOn F y B) (hA : IsClosed A) (hB : IsClosed B) (h : EqOn x y (A ∩ B)) :
    ∃ w, IsSolutionOn F w (A ∪ B) ∧ EqOn x w A ∧ EqOn y w B := by
  classical
  let w := fun t ↦ if t ∈ A then x t else y t
  have ha : EqOn x w A := fun t ht ↦ (ite_eq_left ht).symm
  have hb : EqOn y w B := by
    intro t ht
    by_cases hm : t ∈ A
    · exact (h ⟨hm, ht⟩).symm.trans (ha hm)
    · exact (ite_eq_right hm).symm
  have restrict {u : ℝ → E} {T : Set ℝ} (hu : IsSolutionOn F u T) (he : EqOn u w T) :
      IsSolutionOn F w T := by
    intro t ht
    rw [← he ht]
    exact (hu t ht).congr_of_mem (fun s hs ↦ (he hs).symm) ht
  refine ⟨w, ?_, ha, hb⟩
  intro t ht
  by_cases hta : t ∈ A
  · by_cases htb : t ∈ B
    · exact (restrict hx ha t hta).union (restrict hy hb t htb)
    · apply (restrict hx ha t hta).mono_of_mem_nhdsWithin
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (hB.isOpen_compl.mem_nhds htb)] with s hs hsb
      exact hs.resolve_right hsb
  · apply (restrict hy hb t (ht.resolve_left hta)).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hA.isOpen_compl.mem_nhds hta)] with s hs hsa
    exact hs.resolve_left hsa

/-- The exact restart criterion for extending this particular closed prefix. -/
theorem IsSolutionOn.exists_extension_iff (hx : IsSolutionOn F x (Icc a d)) (had : a ≤ d) :
    (∃ y, IsSolutionFrom F y a ∧ EqOn x y (Icc a d)) ↔ HasSolutionFrom F d (x d) := by
  constructor
  · rintro ⟨y, hy, he⟩
    exact ⟨y, IsSolutionOn.mono (T := Ici a) hy (Ici_subset_Ici.mpr had),
      (he (right_mem_Icc.mpr had)).symm⟩
  · rintro ⟨y, hy, he⟩
    obtain ⟨w, hw, hwx, _⟩ := hx.exists_union (B := Ici d) hy isClosed_Icc isClosed_Ici
      (fun t ht ↦ by rw [le_antisymm ht.1.2 ht.2, he])
    rw [Icc_union_Ici_eq_Ici had] at hw
    exact ⟨w, hw, hwx⟩

/-- A common strictly positive lifetime at every later time and every
state allows repeated continuation. No uniqueness hypothesis is needed. -/
theorem isForwardCompleteFrom_of_uniform_step (hδ : 0 < δ)
    (hstep : ∀ t ≥ a, ∀ z : E, ∃ x, IsSolutionOn F x (Icc t (t + δ)) ∧ x t = z) :
    IsForwardCompleteFrom F a := by
  intro z
  let T (n : ℕ) := a + n * δ
  have hT : Monotone T := fun _ _ h ↦ add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hδ.le)
  have ha (n : ℕ) : a ≤ T n := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hδ.le)
  have hs (n : ℕ) : T (n + 1) = T n + δ := by simp [T, add_mul, add_assoc]
  let Prefix (n : ℕ) := {u : ℝ → E // IsSolutionOn F u (Icc a (T n)) ∧ u a = z}
  obtain ⟨x₀, hx₀, hz⟩ := hstep a le_rfl z
  have hstart : T 0 ≤ a + δ := by simpa [T] using hδ.le
  let first : Prefix 0 := ⟨x₀, hx₀.mono (Icc_subset_Icc le_rfl hstart), hz⟩
  have step (n : ℕ) (u : Prefix n) :
      ∃ v : Prefix (n + 1), EqOn u.val v.val (Icc a (T n)) := by
    obtain ⟨y, hy, he⟩ := hstep (T n) (ha n) (u.val (T n))
    rw [← hs] at hy
    obtain ⟨w, hw, hwx, _⟩ := u.property.1.exists_union hy isClosed_Icc isClosed_Icc
      (fun t ht ↦ by rw [le_antisymm ht.1.2 ht.2.1, he])
    rw [Icc_union_Icc_eq_Icc (ha n) (hT (Nat.le_succ n))] at hw
    exact ⟨⟨w, hw, (hwx (left_mem_Icc.mpr (ha n))).symm.trans u.property.2⟩, hwx⟩
  let u : ∀ n, Prefix n := Nat.rec first (fun n v ↦ (step n v).choose)
  have agree {n m : ℕ} (hnm : n ≤ m) : EqOn (u n).val (u m).val (Icc a (T n)) := by
    induction hnm with
    | refl => exact fun _ _ ↦ rfl
    | @step m h ih =>
      exact fun _ ht ↦ (ih ht).trans ((step m (u m)).choose_spec
        (Icc_subset_Icc le_rfl (hT h) ht))
  have cover (t : ℝ) : ∃ n, t < T n := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((t - a) / δ)
    exact ⟨n, (sub_lt_iff_lt_add'.mp ((div_lt_iff₀ hδ).mp hn))⟩
  let w (t : ℝ) := (u (cover t).choose).val t
  have eq (n : ℕ) : EqOn (u n).val w (Icc a (T n)) := by
    intro t ht
    rcases le_total n (cover t).choose with h | h
    · exact agree h ht
    · exact (agree h ⟨ht.1, (cover t).choose_spec.le⟩).symm
  refine ⟨w, isSolutionFrom_iff_forall_on.mpr ?_, ?_⟩
  · intro d _ t ht
    obtain ⟨n, hn⟩ := cover d
    have sub : Icc a d ⊆ Icc a (T n) := Icc_subset_Icc le_rfl hn.le
    rw [← eq n (sub ht)]
    exact ((u n).property.1.mono sub t ht).congr_of_mem (fun _ h ↦ (eq n (sub h)).symm) ht
  · exact (eq 0 (left_mem_Icc.mpr (ha 0))).symm.trans (u 0).property.2

end SafeAutonomyCBF
