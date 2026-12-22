module

public import ILeanSafeAutonomyCBF.Learning.ReplayChoice

set_option linter.style.header false

/-!
# Augmented optimal holds and finite recursive feasibility (§5.2.4, P1-04)

A sampled optimum supplies neither the loss budgets along a hold nor its
solution. We check physical and learned rows separately. A state-domain
witness supplies a *new* common input at the next tick. Existence uses
N + 1 decisions to construct N full holds, with no hold after the last test.
-/

@[expose] public noncomputable section

open Set SafeAutonomyCBF.SampledData

namespace SafeAutonomyCBF.Learning.Online

variable {P E U J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] (O : Online P E U J)

/-- Two independent reserves along the same actual constant input. -/
structure HoldMargins (θ : P) (C : StateClassifier E J) (i : ℕ) (x : ℝ → E) (u : U) : Prop where
  physical : ∀ j, HasHoldMargin (O.τ.tick i) (O.τ.tick (i + 1))
    (fun t ↦ O.value θ j (t, x t) u)
  learned : ∀ j, HasHoldMargin (O.τ.tick i) (O.τ.tick (i + 1))
    (fun t ↦ O.S.autonomousValue (C.H j) (C.gain j) (C.order j) (x t) u)

/-- Static certificate on the learned core at the specified ticks, including
the terminal tick. No feasibility assumption on a particular trajectory. -/
def CoreWitness (θ : P) (C : StateClassifier E J) : Prop :=
  ∀ i ≤ O.steps, ∀ y ∈ C.core O.S, ∃ u ∈ C.jointInputs O.S y,
    ∀ j, 0 ≤ O.value θ j (O.τ.tick i, y) u

/-- Local execution condition for every selectable optimum. D can restrict
the check to a different region at each tick. The common-input and
attainment obligations are external, so this condition alone may be vacuous. -/
def SafeAdvance (θ : P) (C : StateClassifier E J) (D : ℕ → Set E) : Prop :=
  ∀ i < O.steps, ∀ y ∈ D i, y ∈ C.core O.S → ∀ z,
    (O.augmented θ C (O.τ.tick i, y)).IsOptimal z →
    ∃ x : ℝ → E, x (O.τ.tick i) = y ∧
      IsSolutionOn (O.S.closedLoop fun _ ↦ z.1) x (Icc (O.τ.tick i) (O.τ.tick (i + 1))) ∧
      O.HoldMargins θ C i x z.1 ∧ x (O.τ.tick (i + 1)) ∈ D (i + 1)

/-- Safety throughout the closed horizon and recursive feasibility with
attainment, including a new decision at the terminal tick. -/
structure AugmentedSafety (θ : P) (C : StateClassifier E J) (r : Trial E U) : Prop where
  safe : O.Safe r
  core : ∀ t ∈ Icc (O.τ.tick 0) (O.τ.tick O.steps), r.x t ∈ C.core O.S
  feasible : ∀ i ≤ O.steps, (O.augmented θ C (O.τ.tick i, r.x (O.τ.tick i))).IsFeasible
  optimum : ∀ i ≤ O.steps, (O.augmented θ C (O.τ.tick i, r.x (O.τ.tick i))).HasOptimum

variable {O} {θ : P} {C : StateClassifier E J} {i n : ℕ} {x y : ℝ → E}
  {u : U} {r : Trial E U} {D : ℕ → Set E}

omit [NormedSpace ℝ E] in
/-- A time loss rate A, state sensitivity B and speed bound V give the
computable sample-time reserve (A + B V) Δ. A can be zero for autonomous rows. -/
theorem holdMargin_of_speed {a d A B V : ℝ} {row : ℝ → E → ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hv : 0 ≤ V)
    (speed : ∀ t ∈ Icc a d, dist (x t) (x a) ≤ V * (t - a))
    (loss : ∀ t ∈ Icc a d, row a (x a) - row t (x t) ≤
      A * (t - a) + B * dist (x t) (x a))
    (reserve : (A + B * V) * (d - a) ≤ row a (x a)) :
    HasHoldMargin a d (fun t ↦ row t (x t)) := by
  refine ⟨A + B * V, add_nonneg ha (mul_nonneg hb hv), reserve, fun t ht ↦ ?_⟩
  have h := (loss t ht).trans (add_le_add_right (mul_le_mul_of_nonneg_left (speed t ht) hb) _)
  rw [← mul_assoc, ← add_mul] at h
  exact sub_le_comm.mp h

private theorem margin_congr {a d : ℝ} {f g : ℝ → ℝ} (h : HasHoldMargin a d f)
    (had : a ≤ d) (he : EqOn f g (Icc a d)) : HasHoldMargin a d g := by
  obtain ⟨L, hL, hm, hl⟩ := h
  have hs := he (left_mem_Icc.mpr had)
  exact ⟨L, hL, hm.trans_eq hs, fun t ht ↦ by rw [← hs, ← he ht]; exact hl t ht⟩

private theorem HoldMargins.congr (hm : O.HoldMargins θ C i x u)
    (he : EqOn x y (Icc (O.τ.tick i) (O.τ.tick (i + 1)))) :
    O.HoldMargins θ C i y u := by
  have hd := (O.τ.strict (Nat.lt_succ_self i)).le
  exact ⟨fun j ↦ margin_congr (hm.physical j) hd fun _ ht ↦ by rw [he ht],
    fun j ↦ margin_congr (hm.learned j) hd fun _ ht ↦ by rw [he ht]⟩

/-- The learned margins turn the current admissible input into a common
learned input on the full closed segment. -/
theorem HoldMargins.learned_on (hm : O.HoldMargins θ C i x u) (hu : u ∈ O.S.inputs) :
    ∀ t ∈ Icc (O.τ.tick i) (O.τ.tick (i + 1)), u ∈ C.jointInputs O.S (x t) :=
  fun _ ht ↦ ⟨hu, fun j ↦ ⟨hu, (hm.learned j).nonneg ht⟩⟩

/-- The physical reserves propagate the physical HOCBF levels on this hold.
There is no assumption of optimality for the unaugmented problem. -/
theorem HoldMargins.physical_on (hm : O.HoldMargins θ C i r.x u) (hi : i < O.steps)
    (hu : u ∈ O.S.inputs) (hp : O.Regular θ r)
    (hx : IsSolutionOn (O.S.closedLoop fun _ ↦ u) r.x (Icc (O.τ.tick i) (O.τ.tick (i + 1))))
    (j : J) (h0 : r.x (O.τ.tick i) ∈ O.S.hocbfRegion (O.b j) (O.gain θ j)
      (O.order (O.kind j)) (O.τ.tick i)) :
    ∀ t ∈ Icc (O.τ.tick i) (O.τ.tick (i + 1)),
      r.x t ∈ O.S.hocbfRegion (O.b j) (O.gain θ j) (O.order (O.kind j)) t := by
  have hsub := Icc_subset_Icc (O.τ.strict.monotone (Nat.zero_le i)) (O.τ.strict.monotone hi)
  refine ControlAffineSystem.hocbf_mem_on_of_sign hx h0
    (fun k hk t ht ↦ hp.diff j k hk t (hsub ht))
    (fun k hk t ht ↦ hp.lower j k hk t (hsub ht)) ?_
    (fun t ht ↦ ⟨hu, (hm.physical j).nonneg ht⟩)
  intro k hk s hs
  rw [gain, powerGain, ite_eq_right hs.not_ge]
  exact neg_nonpos.mpr (mul_nonneg (hp.scale j k hk)
    (Real.rpow_nonneg (neg_nonneg.mpr hs.le) _))

/-- A single-step instance of LEARN-081 with explicit reserves. The next
input may change. No hold with that next input is asserted here. -/
theorem HoldMargins.next (hm : O.HoldMargins θ C i x u) (hi : i < O.steps)
    (ha : 0 ≤ O.τ.tick 0) (hc : x (O.τ.tick i) ∈ C.core O.S)
    (hr : C.Regular O.S) (hu : u ∈ O.S.inputs)
    (hx : IsSolutionOn (O.S.closedLoop fun _ ↦ u) x (Icc (O.τ.tick i) (O.τ.tick (i + 1))))
    (hj : O.CoreWitness θ C) :
    x (O.τ.tick (i + 1)) ∈ C.core O.S ∧
      (O.augmented θ C (O.τ.tick (i + 1), x (O.τ.tick (i + 1)))).IsFeasible :=
  augmented_next hr (ha.trans (O.τ.strict.monotone (Nat.zero_le i)))
    (O.τ.strict (Nat.lt_succ_self i)).le hc hx (hm.learned_on hu) (hj _ hi)

/-- A common witness is needed only for new decisions. Held controls
are checked by their own row reserves throughout the interval. -/
theorem Window.certify (h : O.Window θ (some C) O.initial r O.steps)
    (ha : 0 ≤ O.τ.tick 0) (h0 : O.InitialOK θ) (hc : O.initial ∈ C.core O.S)
    (hr : C.Regular O.S) (hp : O.Regular θ r)
    (hm : ∀ i < O.steps, O.HoldMargins θ C i r.x (r.z i).1)
    (hj : O.CoreWitness θ C) (hb : IsCompact O.S.inputs) (ht : Continuous O.C) :
    O.AugmentedSafety θ C r := by
  let valid (t : ℝ) := r.x t ∈ C.core O.S ∧ ∀ j,
    r.x t ∈ O.S.hocbfRegion (O.b j) (O.gain θ j) (O.order (O.kind j)) t
  have all (k : ℕ) (hk : k ≤ O.steps) :
      ∀ t ∈ Icc (O.τ.tick 0) (O.τ.tick k), valid t := by
    induction k with
    | zero =>
      intro t hd
      rw [Icc_self, mem_singleton_iff] at hd
      subst t
      exact ⟨h.start.symm ▸ hc, fun j ↦ h.start.symm ▸ (h0 j).2⟩
    | succ k ih =>
      have prior := ih (Nat.le_of_succ_le hk)
      intro t hd
      rcases le_total t (O.τ.tick k) with hl | hl
      · exact prior t ⟨hd.1, hl⟩
      have hstart := O.τ.strict.monotone (Nat.zero_le k)
      have now := prior _ ⟨hstart, le_rfl⟩
      have hu := (augmented_feasible_iff.mp (h.optimal k hk).1).2.1
      exact ⟨hr.core_on (ha.trans hstart) (h.ode k hk) now.1
          ((hm k hk).learned_on hu) t ⟨hl, hd.2⟩,
        fun j ↦ (hm k hk).physical_on hk hu hp (h.ode k hk) j (now.2 j) t ⟨hl, hd.2⟩⟩
  have hall := all O.steps le_rfl
  have hw (i : ℕ) (hi : i ≤ O.steps) := hj i hi _ (hall _
    ⟨O.τ.strict.monotone (Nat.zero_le i), O.τ.strict.monotone hi⟩).1
  exact ⟨fun t hd j ↦ (hall t hd).2 j 0 (h0 j).1, fun t hd ↦ (hall t hd).1,
    fun i hi ↦ augmented_isFeasible_iff.mpr (hw i hi),
    fun i hi ↦ (augmented_hasOptimum_iff hb ht).mpr (hw i hi)⟩

/-- Induct on actual optimal prefixes. A certified solution for the same
constant input agrees with the given replay on the entire closed hold. -/
private theorem Window.reached (h : O.Window θ (some C) O.initial r n) (hn : n ≤ O.steps)
    (ha : 0 ≤ O.τ.tick 0) (hc : O.initial ∈ C.core O.S) (hr : C.Regular O.S)
    (hd : O.initial ∈ D 0) (hs : O.SafeAdvance θ C D) :
    r.x (O.τ.tick n) ∈ D n ∧ r.x (O.τ.tick n) ∈ C.core O.S ∧
      ∀ i < n, O.HoldMargins θ C i r.x (r.z i).1 := by
  induction n with
  | zero => rw [h.start]; exact ⟨hd, hc, by simp⟩
  | succ n ih =>
    have prev : O.Window θ (some C) O.initial r n :=
      ⟨h.start, fun i hi ↦ h.optimal i (by omega), fun i hi ↦ h.ode i (by omega)⟩
    obtain ⟨hD, hC, hm⟩ := ih prev (Nat.le_of_succ_le hn)
    have opt : (O.augmented θ C (O.τ.tick n, r.x (O.τ.tick n))).IsOptimal (r.z n) :=
      h.optimal n (Nat.lt_succ_self _)
    obtain ⟨x, he, hx, hmx, hend⟩ := hs n hn _ hD hC _ opt
    have ho := h.ode n (Nat.lt_succ_self n)
    have same := ControlAffineSystem.constantInput_unique hx ho he
    have last := right_mem_Icc.mpr (O.τ.strict (Nat.lt_succ_self n)).le
    have hm' := hmx.congr same
    have hu := (augmented_feasible_iff.mp opt.1).2.1
    have hc' := hr.core_on (ha.trans (O.τ.strict.monotone (Nat.zero_le n)))
      ho hC (hm'.learned_on hu) _ last
    refine ⟨same last ▸ hend, hc', fun i hi ↦ ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hl
    · exact hm'
    · exact hm i hl

/-- Every actual augmented optimal prefix has a feasible successor with
an attained minimum. No uniqueness of the optimal decision is required. -/
theorem Window.next_of_advance (h : O.Window θ (some C) O.initial r n) (hn : n ≤ O.steps)
    (ha : 0 ≤ O.τ.tick 0) (hc : O.initial ∈ C.core O.S) (hr : C.Regular O.S)
    (hd : O.initial ∈ D 0) (hj : O.CoreWitness θ C) (hb : IsCompact O.S.inputs)
    (ht : Continuous O.C) (hs : O.SafeAdvance θ C D) :
    r.x (O.τ.tick n) ∈ D n ∧ r.x (O.τ.tick n) ∈ C.core O.S ∧
      (O.augmented θ C (O.τ.tick n, r.x (O.τ.tick n))).IsFeasible ∧
      (O.augmented θ C (O.τ.tick n, r.x (O.τ.tick n))).HasOptimum := by
  obtain ⟨hd', hc', _⟩ := h.reached hn ha hc hr hd hs
  have hw := hj n hn _ hc'
  exact ⟨hd', hc', augmented_isFeasible_iff.mpr hw, (augmented_hasOptimum_iff hb ht).mpr hw⟩

/-- The local continuation condition entails the margins on *any* complete
optimal window, so safety does not depend on a tie-breaking choice. -/
theorem Window.certify_of_advance (h : O.Window θ (some C) O.initial r O.steps)
    (ha : 0 ≤ O.τ.tick 0) (h0 : O.InitialOK θ) (hc : O.initial ∈ C.core O.S)
    (hr : C.Regular O.S) (hd : O.initial ∈ D 0) (hj : O.CoreWitness θ C)
    (hb : IsCompact O.S.inputs) (ht : Continuous O.C) (hs : O.SafeAdvance θ C D)
    (hp : O.Regular θ r) : O.AugmentedSafety θ C r :=
  h.certify ha h0 hc hr hp (h.reached le_rfl ha hc hr hd hs).2.2 hj hb ht

/-- Use a budget of N+1 queries so that every one of the N holds must
actually be executed. The last query consumes no new hold. -/
theorem canAdvance_augmented (ha : 0 ≤ O.τ.tick 0) (hc : O.initial ∈ C.core O.S)
    (hr : C.Regular O.S) (hd : O.initial ∈ D 0) (hj : O.CoreWitness θ C)
    (hb : IsCompact O.S.inputs) (ht : Continuous O.C) (hs : O.SafeAdvance θ C D) :
    O.CanAdvance θ (O.steps + 1) (some C) O.initial anyInput := by
  intro i hi r h _ _ _
  have hk : i < O.steps := Nat.lt_of_succ_lt_succ hi
  obtain ⟨hD, hC, _, z, hz⟩ := h.toWindow.next_of_advance hk.le ha hc hr hd hj hb ht hs
  obtain ⟨x, he, hx, _⟩ := hs i hk _ hD hC z hz
  exact ⟨z, hz, trivial, x, he, hx⟩

/-- Finite recursive feasibility gives an actual window, rather than an
implication about windows that might never exist. The last infeasible
branch is impossible even if the horizon has zero holds. -/
theorem exists_augmented_safe (ha : 0 ≤ O.τ.tick 0) (h0 : O.InitialOK θ)
    (hc : O.initial ∈ C.core O.S) (hr : C.Regular O.S) (hd : O.initial ∈ D 0)
    (hj : O.CoreWitness θ C) (hb : IsCompact O.S.inputs) (ht : Continuous O.C)
    (hs : O.SafeAdvance θ C D)
    (hp : ∀ r, O.Window θ (some C) O.initial r O.steps → O.Regular θ r) :
    ∃ r, O.Window θ (some C) O.initial r O.steps ∧ O.AugmentedSafety θ C r := by
  have adv := canAdvance_augmented ha hc hr hd hj hb ht hs
  obtain ⟨_, q, k, hk, hq, r, h, hv⟩ := adv.exists_label (Nat.succ_pos _)
  have hw := h.toWindow
  rcases hv with ⟨_, hq', _⟩ | ⟨_, hf⟩
  · obtain rfl : k = O.steps := by omega
    exact ⟨r, hw, hw.certify_of_advance ha h0 hc hr hd hj hb ht hs (hp r hw)⟩
  · exact (hf (hw.next_of_advance (Nat.le_of_lt_succ hk) ha hc hr hd hj hb ht hs).2.2.1).elim

end SafeAutonomyCBF.Learning.Online
