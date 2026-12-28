module

public import ILeanSafeAutonomyCBF.EventDriven.HighUniform

set_option linter.style.header false

/-!
# One certified envelope for command-dependent levels

Only the levels may depend on the command. The plant model, directions,
comparison functions and monitors are fixed during the search. Bound the
coefficients over admissible commands times the monitor box, then instantiate
the levels at the command actually returned. The resulting row can be strict
even when no individual search domain equals the common outer box.
-/

@[expose] public noncomputable section

open Set SafeAutonomyCBF.ModelMatching

namespace SafeAutonomyCBF.EventDriven

variable {E U ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {m : ℕ}
  {P : HighData E U ι κ m} {L : U → ℕ → Jet E m → ℝ}
  {R : Envelope κ} {r : ℝ} {v : U}

namespace HighData

/-- Differentiate the chosen levels with the command held fixed. -/
def forInput (P : HighData E U ι κ m) (L : U → ℕ → Jet E m → ℝ) (v : U) :
    HighData E U ι κ m := { P with level := L v }

theorem forInput_points (P : HighData E U ι κ m) (L : U → ℕ → Jet E m → ℝ) (v : U) :
    (P.forInput L v).points = {q ∈ P.monitorBox | ∀ i < m, 0 ≤ L v i q.1} := by
  ext q
  exact mem_points_iff_box_safe

/-- Even an empty candidate set admits a common domain. Agreement of
membership is weaker than equality of the levels or their derivatives. -/
theorem fixed_points_iff (P : HighData E U ι κ m) (L : U → ℕ → Jet E m → ℝ) :
    (∃ B, ∀ v ∈ P.A.inputs, (P.forInput L v).points = B) ↔
      ∀ v ∈ P.A.inputs, ∀ w ∈ P.A.inputs, ∀ q ∈ P.monitorBox,
        ((∀ i < m, 0 ≤ L v i q.1) ↔ ∀ i < m, 0 ≤ L w i q.1) := by
  constructor
  · rintro ⟨B, hB⟩ v hv w hw q hq
    have heq := (hB v hv).trans (hB w hw).symm
    have he := Set.ext_iff.mp heq q
    simpa only [forInput_points, mem_ofPred_eq, hq, true_and] using he
  · intro h
    refine ⟨{q ∈ P.monitorBox | ∀ v ∈ P.A.inputs, ∀ i < m, 0 ≤ L v i q.1}, fun v hv ↦ ?_⟩
    rw [forInput_points]
    ext q
    exact ⟨fun hq ↦ ⟨hq.1, fun w hw ↦ (h v hv w hw q hq.1).mp hq.2⟩,
      fun hq ↦ ⟨hq.1, hq.2 v hv⟩⟩

end HighData

/-- All inequalities hold on the same outer set, without assuming safety.
Ordered endpoints also make sense when the monitored set is empty. -/
structure CommonBound (P : HighData E U ι κ m) (L : U → ℕ → Jet E m → ℝ)
    (R : Envelope κ) (r : ℝ) : Prop where
  ordered : ∀ i, R.lo i ≤ R.hi i
  drift : ∀ v ∈ P.A.inputs, ∀ q ∈ P.monitorBox, R.f ≤ (P.forInput L v).drift q
  comparison : ∀ v ∈ P.A.inputs, ∀ q ∈ P.monitorBox, R.k ≤ (P.forInput L v).comparison q
  noise : ∀ v ∈ P.A.inputs, ∀ q ∈ P.monitorBox, R.d ≤ (P.forInput L v).noise q
  remainder : ∀ v ∈ P.A.inputs, ∀ q ∈ P.monitorBox, r ≤ (P.forInput L v).remainder q
  lo : ∀ v ∈ P.A.inputs, ∀ q ∈ P.monitorBox, ∀ i, R.lo i ≤ (P.forInput L v).col i q
  hi : ∀ v ∈ P.A.inputs, ∀ q ∈ P.monitorBox, ∀ i, (P.forInput L v).col i q ≤ R.hi i

namespace CommonBound

/-- Joint continuity on the compact product is required here. Continuity
for each fixed command alone does not supply a uniform finite bound. -/
theorem exists_of_compact
    (hn : (P.A.inputs ×ˢ P.monitorBox).Nonempty)
    (hc : IsCompact (P.A.inputs ×ˢ P.monitorBox))
    (hf : ContinuousOn (fun t ↦ (P.forInput L t.1).drift t.2) (P.A.inputs ×ˢ P.monitorBox))
    (hk : ContinuousOn (fun t ↦ (P.forInput L t.1).comparison t.2) (P.A.inputs ×ˢ P.monitorBox))
    (hd : ContinuousOn (fun t ↦ (P.forInput L t.1).noise t.2) (P.A.inputs ×ˢ P.monitorBox))
    (hr : ContinuousOn (fun t ↦ (P.forInput L t.1).remainder t.2) (P.A.inputs ×ˢ P.monitorBox))
    (hg : ∀ i, ContinuousOn (fun t ↦ (P.forInput L t.1).col i t.2)
      (P.A.inputs ×ˢ P.monitorBox)) :
    ∃ (R : Envelope κ) (r : ℝ), CommonBound P L R r := by
  obtain ⟨f, h₁⟩ := (hc.image_of_continuousOn hf).exists_isLeast (hn.image _)
  obtain ⟨k, h₂⟩ := (hc.image_of_continuousOn hk).exists_isLeast (hn.image _)
  obtain ⟨d, h₃⟩ := (hc.image_of_continuousOn hd).exists_isLeast (hn.image _)
  obtain ⟨s, h₄⟩ := (hc.image_of_continuousOn hr).exists_isLeast (hn.image _)
  choose lo h₅ using fun i ↦ (hc.image_of_continuousOn (hg i)).exists_isLeast (hn.image _)
  choose hi h₆ using fun i ↦ (hc.image_of_continuousOn (hg i)).exists_isGreatest (hn.image _)
  exact ⟨⟨f, k, d, lo, hi⟩, s, fun i ↦ (h₅ i).2 (h₆ i).1,
    fun v hv q hq ↦ h₁.2 ⟨(v, q), ⟨hv, hq⟩, rfl⟩,
    fun v hv q hq ↦ h₂.2 ⟨(v, q), ⟨hv, hq⟩, rfl⟩,
    fun v hv q hq ↦ h₃.2 ⟨(v, q), ⟨hv, hq⟩, rfl⟩,
    fun v hv q hq ↦ h₄.2 ⟨(v, q), ⟨hv, hq⟩, rfl⟩,
    fun v hv q hq i ↦ (h₅ i).2 ⟨(v, q), ⟨hv, hq⟩, rfl⟩,
    fun v hv q hq i ↦ (h₆ i).2 ⟨(v, q), ⟨hv, hq⟩, rfl⟩⟩

/-- Restrict the common inequalities to the selected safe domain. -/
theorem bound (h : CommonBound P L R r) (hv : v ∈ P.A.inputs) :
    HighBound (P.forInput L v) (R.withRemainder r) := by
  have sub : (P.forInput L v).points ⊆ P.monitorBox :=
    fun _ hq ↦ (HighData.mem_points_iff_box_safe.mp hq).1
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ h.lo v hv q (sub hq), fun q hq ↦ h.hi v hv q (sub hq)⟩
  exact add_le_add (add_le_add (add_le_add (h.drift v hv q (sub hq))
    (h.remainder v hv q (sub hq))) (h.comparison v hv q (sub hq))) (h.noise v hv q (sub hq))

/-- Construct a single decision problem with fixed coefficients even if
the exact domains for two competing commands differ. -/
def program (h : CommonBound P L R r) (box : InputBox U κ) (hb : P.A.inputs = box.inputs)
    (target : E) {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p) : Program E U κ where
  model := P.A
  y := P.center
  target := target
  ε := ε
  ε_pos := hε
  box := box
  inputs_eq := hb
  dir := P.dir
  R := R.withRemainder r
  ordered := h.ordered
  p := p
  p_pos := hp

variable [Fintype κ]

/-- The robust row is valid on the entire monitor box for its own command. -/
theorem row_le (h : CommonBound P L R r) {u : κ → ℝ} (hu : command P.dir u ∈ P.A.inputs)
    {q : Jet E m × E} (hq : q ∈ P.monitorBox) :
    (R.withRemainder r).row u ≤
      (P.forInput L (command P.dir u)).terminal q.1 (command P.dir u) q.2 := by
  refine le_trans ?_ (HighData.expand (P.forInput L (command P.dir u)) q u).ge
  exact Robust.robustRow_le
    (add_le_add (add_le_add (add_le_add (h.drift _ hu q hq)
      (h.remainder _ hu q hq)) (h.comparison _ hu q hq)) (h.noise _ hu q hq))
    (h.lo _ hu q hq) (h.hi _ hu q hq)

/-- The common bounds cannot improve on the separate exact extrema for
this candidate. The column comparison reverses when a coordinate is negative. -/
theorem row_le_exact (h : CommonBound P L R r) {u : κ → ℝ}
    (hu : command P.dir u ∈ P.A.inputs) {S : Envelope κ} {s : ℝ}
    (hs : HighExact (P.forInput L (command P.dir u)) S s) :
    (R.withRemainder r).row u ≤ (S.withRemainder s).row u := by
  let Q := P.forInput L (command P.dir u)
  have get {g : Jet E m × E → ℝ} {w : ℝ} (hw : w ∈ g '' Q.points) :
      ∃ q ∈ P.monitorBox, g q = w := by
    obtain ⟨q, hq, he⟩ := hw
    exact ⟨q, (HighData.mem_points_iff_box_safe.mp hq).1, he⟩
  obtain ⟨qf, hf, ef⟩ := get hs.drift.1
  obtain ⟨qk, hk, ek⟩ := get hs.comparison.1
  obtain ⟨qd, hd, ed⟩ := get hs.noise.1
  obtain ⟨qr, hr, er⟩ := get hs.remainder.1
  refine add_le_add (add_le_add (add_le_add (add_le_add
    ((h.drift _ hu qf hf).trans ef.le) ((h.remainder _ hu qr hr).trans er.le))
    ((h.comparison _ hu qk hk).trans ek.le)) ((h.noise _ hu qd hd).trans ed.le))
    (Finset.sum_le_sum fun i _ ↦ ?_)
  change Robust.signedTerm (R.lo i) (R.hi i) (u i) ≤ Robust.signedTerm (S.lo i) (S.hi i) (u i)
  unfold Robust.signedTerm
  split
  · obtain ⟨q, hq, eq⟩ := get (hs.lo i).1
    exact mul_le_mul_of_nonneg_right ((h.lo _ hu q hq i).trans eq.le) ‹_›
  · obtain ⟨q, hq, eq⟩ := get (hs.hi i).1
    exact mul_le_mul_of_nonpos_right (eq.ge.trans (h.hi _ hu q hq i)) (le_of_not_ge ‹_›)

theorem program_isFeasible_iff (h : CommonBound P L R r) (box : InputBox U κ)
    (hb : P.A.inputs = box.inputs) (target : E) {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p) :
    (h.program box hb target hε hp).point.IsFeasible ↔
      ∃ u, command P.dir u ∈ P.A.inputs ∧ 0 ≤ (R.withRemainder r).row u := by
  rw [hb]
  exact (h.program box hb target hε hp).isFeasible_iff

/-- The selected tower must be consistent for that same command on the
whole monitor box. A uniform bound alone says nothing about this identity. -/
theorem safe_of_feasible [Finite ι] {F : E → U → E} {x y : ℝ → E} {a b ε p : ℝ}
    (h : CommonBound P L R r) {box : InputBox U κ} {hb : P.A.inputs = box.inputs}
    {target : E} {hε : 0 < ε} {hp : 0 < p} {z : (κ → ℝ) × ℝ}
    (hm : 1 < m) (hf : (h.program box hb target hε hp).point.Feasible z)
    (hu : ∀ v ∈ P.A.inputs, (P.forInput L v).UniformOn {v})
    (hy : MapsTo y (Icc a b) P.X) (hc : P.center = y a)
    (run : IsJointRunOn F P.A (fun _ ↦ command P.dir z.1) x y (Icc a b))
    (he : ContDiffOn ℝ m (stateError x y) (Icc a b))
    (hL : ∀ t ∈ Ico a b, 0 < (R.withRemainder r).row z.1 ∨
      (P.forInput L (command P.dir z.1)).highest (jetAt m x y (Icc a b) t) ≠ 0)
    (hs : ∀ i < m, ∀ w < (0 : ℝ), P.α i w ≤ 0) (hz : P.α (m - 1) 0 = 0)
    (hinit : (P.forInput L (command P.dir z.1)).Safe (jetAt m x y (Icc a b) a))
    (hi : (highObserve (m := m) P.c x y (Icc a b) a P.w P.v P.s).Inside a)
    (first : FirstAfter (highObserve (m := m) P.c x y (Icc a b) a P.w P.v P.s).Hit a b) :
    ∀ t ∈ Icc a b, 0 ≤ P.b (x t) ∧
      (P.forInput L (command P.dir z.1)).Safe (jetAt m x y (Icc a b) t) ∧
      0 ≤ (P.forInput L (command P.dir z.1)).terminal (jetAt m x y (Icc a b) t)
        (command P.dir z.1) (iteratedDerivWithin m (stateError x y) (Icc a b) t) := by
  have hv : command P.dir z.1 ∈ P.A.inputs := hb.symm ▸ hf.1.1
  have hl := (hu _ hv).on_hold (by omega) (mem_singleton _) hy hc run he hi first
  obtain ⟨hin, hw⟩ := HighMonitor.bounds_until_first
    (regular_highObserve (fun t ht ↦ (run.model t ht).continuousWithinAt) he
      (uniqueDiffOn_Icc first.1)) hi first
  exact (h.bound hv).on_hold (by omega) first.1 hf.1.2 hy hc run he hl hL hs hz hinit hin hw

end CommonBound

end SafeAutonomyCBF.EventDriven
