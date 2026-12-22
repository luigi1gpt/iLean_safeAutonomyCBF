module

public import Examples.RobotDisks
public import ILeanSafeAutonomyCBF.Learning.Horizon

/-! # Section 5.2.6. Extending an optimal prefix by an exact hold

At each switch the state is shared by the adjacent closed intervals.
The input and hence the one-sided derivatives may change there.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning SafeAutonomyCBF.ControlAffineSystem

namespace Examples.RobotDisks

@[expose] public noncomputable section

/-- Some optimal replay completes the first n holds, and every such replay
has the same state at the next decision. -/
def ForcedPrefix (w : State) (n : ℕ) (z : State) : Prop :=
  (∃ r, O.Window () none w r n) ∧
    ∀ r, O.Window () none w r n → r.x (O.τ.tick n) = z

namespace ForcedPrefix

theorem zero (w : State) : ForcedPrefix w 0 w :=
  ⟨⟨⟨fun _ ↦ w, fun _ ↦ 0⟩, rfl, by simp, by simp⟩, fun _ h ↦ h.start⟩

private theorem solution_congr {F : ℝ × State → State} {x y : ℝ → State} {T : Set ℝ}
    (h : IsSolutionOn F x T) (he : EqOn y x T) : IsSolutionOn F y T := by
  intro t ht
  rw [he ht]
  exact (h t ht).congr (fun _ hs ↦ he hs) (he ht)

variable {w z : State} {n : ℕ}

/-- Append a uniquely optimal decision and its held solution. Existence
uses a piecewise trajectory, while endpoint uniqueness applies to every
candidate trajectory on the longer window. -/
theorem next {d : Input × ℝ} {f : ℝ → State} (h : ForcedPrefix w n z)
    (opt : ∀ y, (O.problem () (O.τ.tick n, z)).IsOptimal y ↔ y = d)
    (start : f (O.τ.tick n) = z)
    (ode : IsSolutionOn (S.closedLoop fun _ ↦ d.1) f (Icc (O.τ.tick n) (O.τ.tick (n + 1)))) :
    ForcedPrefix w (n + 1) (f (O.τ.tick (n + 1))) := by
  constructor
  · obtain ⟨r, hr⟩ := h.1
    let q : Trial State Input :=
      ⟨fun t ↦ if t ≤ O.τ.tick n then r.x t else f t,
        fun i ↦ if i < n then r.z i else d⟩
    have left (t : ℝ) (ht : t ≤ O.τ.tick n) : q.x t = r.x t := ite_eq_left ht
    have right (t : ℝ) (ht : O.τ.tick n ≤ t) : q.x t = f t := by
      rcases ht.eq_or_lt with he | hl
      · subst t
        rw [left _ le_rfl, h.2 r hr, start]
      · exact ite_eq_right hl.not_ge
    have old (i : ℕ) (hi : i < n) : q.z i = r.z i := ite_eq_left hi
    have last : q.z n = d := ite_eq_right (lt_irrefl n)
    refine ⟨q, (left _ (O.τ.strict.monotone (Nat.zero_le n))).trans hr.start, ?_, ?_⟩
    · intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he | hl
      · subst i
        rw [last, right _ le_rfl, start]
        exact (opt d).mpr rfl
      · rw [old i hl, left _ (O.τ.strict.monotone hl.le)]
        exact hr.optimal i hl
    · intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he | hl
      · subst i
        rw [last]
        exact solution_congr ode fun t ht ↦ right t ht.1
      · rw [old i hl]
        exact solution_congr (hr.ode i hl) fun t ht ↦
          left t (ht.2.trans (O.τ.strict.monotone hl))
  · intro r hr
    have hz := h.2 r ⟨hr.start, fun i hi ↦ hr.optimal i (by omega),
      fun i hi ↦ hr.ode i (by omega)⟩
    have ho := hr.optimal n (Nat.lt_succ_self n)
    rw [hz] at ho
    have hd := hr.ode n (Nat.lt_succ_self n)
    rw [(opt _).mp ho] at hd
    exact constantInput_unique hd ode (hz.trans start.symm)
      (right_mem_Icc.mpr (O.τ.strict.monotone (Nat.le_succ n)))

theorem positive (h : ForcedPrefix w n z) (hn : 0 < n) : O.HasQPPath () n w := by
  obtain ⟨_, hr⟩ := h.1
  exact Online.feedbackLabel_none_iff.mp ⟨n, hr.label hn⟩

theorem failure (h : ForcedPrefix w n z)
    (hf : ¬ (O.problem () (O.τ.tick n, z)).IsFeasible) : ¬ O.HasQPPath () (n + 1) w := by
  rintro ⟨r, hr⟩
  obtain ⟨_, hp, hs⟩ := Online.positive_label_iff.mp hr
  have hz := h.2 r (Online.window_none_iff.mpr hp)
  exact hf (hz ▸ hs n (Nat.lt_succ_self n))

end ForcedPrefix
end
end Examples.RobotDisks
