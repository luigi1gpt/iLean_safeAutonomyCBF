module

public import ILeanSafeAutonomyCBF.CBF.Basic
public import ILeanSafeAutonomyCBF.HOCBF.Expansion

set_option linter.style.header false

/-!
# Definition 3.3 and (3.7) with separate pure derivatives

The spatial boundary row is checked independently of the full drift row.
Transferring feasibility to the recursive test needs a comparison, and
applying it to a solution also requires a comparison along that solution.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.ControlAffineSystem

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- The inputs in (3.7), including the original control constraints. -/
def bookInputs (S : ControlAffineSystem E U) (b : ℝ × E → ℝ) (α : ℕ → ℝ → ℝ)
    (m : ℕ) (p : ℝ × E) : Set U := {u ∈ S.inputs | 0 ≤ S.bookValue b α m p u}

/-- Classical derivatives needed to take n separate spatial and time
derivatives. This excludes default values of fderiv on singular slices. -/
def HasPureDerivatives (S : ControlAffineSystem E U) (b : ℝ × E → ℝ)
    (n : ℕ) (a : ℝ) : Prop :=
  ∀ j < n, ∀ t ≥ a, ∀ z, DifferentiableAt ℝ (S.iteratedLieF (fun w ↦ b (t, w)) j) z ∧
    DifferentiableAt ℝ (fun s ↦ (timePartial^[j]) b (s, z)) t

/-- Every derivative in the pure expansion is checked, including the
individual terms of O. The last gain is never differentiated. -/
structure HasBookDerivatives (S : ControlAffineSystem E U) (b : ℝ × E → ℝ)
    (α : ℕ → ℝ → ℝ) (m : ℕ) (a : ℝ) : Prop where
  output : S.HasPureDerivatives b m a
  gains : ∀ i < m - 1,
    S.HasPureDerivatives (α i ∘ S.hocbfPsi b α i) (m - 1 - i) a

/-- Reading (3.6) with spatial Lie derivatives at fixed time. The common
regularity and degree requirements are those of HasHOCBFChain. -/
structure IsBookHOCBFWith (S : ControlAffineSystem E U) (b : ℝ × E → ℝ)
    (α : ℕ → ℝ → ℝ) (m : ℕ) (a : ℝ) : Prop where
  chain : S.HasHOCBFChain b α m a
  regular : S.HasBookDerivatives b α m a
  boundary : ∀ t ≥ a, ∀ z, b (t, z) = 0 →
    S.timeLieG (fun p ↦ S.iteratedLieF (fun x ↦ b (p.1, x)) (m - 1) p.2) (t, z) ≠ 0
  sup_nonneg : ∀ t ≥ a, ∀ z ∈ S.hocbfRegion b α m t, (0 : EReal) ≤
    ⨆ u : S.inputs, (S.bookValue b α m (t, z) u : EReal)

/-- Existential gain version of the pure derivative reading of Definition 3.3. -/
def IsBookHOCBF (S : ControlAffineSystem E U) (b : ℝ × E → ℝ) (m : ℕ) (a : ℝ) : Prop :=
  ∃ α, S.IsBookHOCBFWith b α m a

variable {S : ControlAffineSystem E U} {b : ℝ × E → ℝ} {α : ℕ → ℝ → ℝ}
  {i m : ℕ} {a t : ℝ} {z : E} {p : ℝ × E} {u : U}

/-- Pointwise admissibility for the spatial plus time expansion. -/
theorem mem_bookInputs_iff :
    u ∈ S.bookInputs b α m p ↔ u ∈ S.inputs ∧ 0 ≤ S.bookValue b α m p u := Iff.rfl

/-- An admissible choice at every point certifies the supremum in (3.6). -/
theorem isBookHOCBFWith_of_inputs (h : S.HasHOCBFChain b α m a)
    (hreg : S.HasBookDerivatives b α m a)
    (hboundary : ∀ t ≥ a, ∀ z, b (t, z) = 0 →
      S.timeLieG (fun p ↦ S.iteratedLieF (fun x ↦ b (p.1, x)) (m - 1) p.2) (t, z) ≠ 0)
    (hchoose : ∀ t ≥ a, ∀ z ∈ S.hocbfRegion b α m t, ∃ u, u ∈ S.bookInputs b α m (t, z)) :
    S.IsBookHOCBFWith b α m a := by
  refine ⟨h, hreg, hboundary, fun t ht z hz ↦ ?_⟩
  obtain ⟨u, hu, hv⟩ := hchoose t ht z hz
  exact le_iSup_of_le (⟨u, hu⟩ : S.inputs) (EReal.coe_nonneg.mpr hv)

/-- On compact input sets the printed bracket attains an admissible maximum. -/
theorem IsBookHOCBFWith.exists_isMaxOn (h : S.IsBookHOCBFWith b α m a)
    (hc : IsCompact S.inputs) (ht : a ≤ t) (hz : z ∈ S.hocbfRegion b α m t) :
    ∃ u ∈ S.bookInputs b α m (t, z), IsMaxOn (S.bookValue b α m (t, z)) S.inputs u := by
  have hs := h.sup_nonneg t ht z hz
  obtain ⟨w, _⟩ := lt_iSup_iff.mp (EReal.bot_lt_zero.trans_le hs)
  have hcont : Continuous (S.bookValue b α m (t, z)) :=
    (((continuous_const.add (S.lieG _ _).continuous).add continuous_const).add
      continuous_const).add continuous_const
  obtain ⟨u, hu, hm⟩ := hc.exists_isMaxOn ⟨w, w.property⟩ hcont.continuousOn
  exact ⟨u, ⟨hu, EReal.coe_nonneg.mp
    (hs.trans (iSup_le fun v : S.inputs ↦
      EReal.coe_le_coe_iff.mpr (isMaxOn_iff.mp hm v v.property)))⟩, hm⟩

/-- Equality of the two expressions on admissible controls gives equal input sets. -/
theorem bookInputs_eq_hocbfInputs_of_eq
    (he : ∀ u ∈ S.inputs, S.bookValue b α m p u = S.hocbfValue b α m p u) :
    S.bookInputs b α m p = S.hocbfInputs b α m p := by
  ext u
  rw [mem_bookInputs_iff, mem_hocbfInputs_iff]
  exact and_congr_right fun hu ↦ by rw [he u hu]

/-- A lower bound on the true expression transfers the supremum condition
without using compactness. It does not select a controller. -/
theorem IsBookHOCBFWith.toHOCBFWith_of_le (h : S.IsBookHOCBFWith b α m a)
    (hle : ∀ t ≥ a, ∀ z ∈ S.hocbfRegion b α m t, ∀ u ∈ S.inputs,
      S.bookValue b α m (t, z) u ≤ S.hocbfValue b α m (t, z) u) :
    S.IsHOCBFWith b α m a := by
  refine ⟨h.chain, fun t ht z hz ↦ (h.sup_nonneg t ht z hz).trans ?_⟩
  exact iSup_mono fun u ↦ EReal.coe_le_coe_iff.mpr (hle t ht z hz u u.property)

/-- The spatial expansion at order one is exactly the Chapter 2 expression
when the output is time independent. -/
theorem bookValue_one_autonomous (S : ControlAffineSystem E U) (c : E → ℝ)
    (α : ℕ → ℝ → ℝ) (p : ℝ × E) (u : U) :
    S.bookValue (c ∘ Prod.snd) α 1 p u = S.cbfValue c (α 0) p.2 u := by
  rw [bookValue_autonomous S c α Nat.one_pos]
  simp only [autonomousValue, Nat.sub_self, Finset.sum_range_zero, add_zero]
  rfl

/-- At order one the recursive test for a state output selects precisely
the same controls as (2.13). -/
theorem hocbfInputs_one_autonomous (S : ControlAffineSystem E U) (c : E → ℝ)
    (α : ℕ → ℝ → ℝ) (p : ℝ × E) :
    S.hocbfInputs (c ∘ Prod.snd) α 1 p = S.safeInputs c (α 0) p.2 := by
  ext u
  rw [mem_hocbfInputs_iff, hocbfValue, hocbfPsi_autonomous]
  change (u ∈ S.inputs ∧ 0 ≤ S.lieF c p.2 + α 0 (c p.2) + S.lieG c p.2 u) ↔ _
  rw [add_right_comm]
  rfl

/-- A recursive certificate of order one for a state output specializes
to Definition 2.3. The converse would need stronger regularity and degree
conditions on the whole state space. -/
theorem IsHOCBFWith.toCBFWith {c : E → ℝ} (h : S.IsHOCBFWith (c ∘ Prod.snd) α 1 a) :
    S.IsCBFWith c (α 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    exact (h.chain.smooth a le_rfl z).comp z (contDiffAt_const.prodMk contDiffAt_id)
  · rcases h.chain.gain 0 Nat.one_pos with ⟨d, hk, _, hd⟩ | ⟨hk, _⟩
    · exact Or.inl ⟨d, hk, fun z _ ↦ hd a le_rfl z⟩
    · exact Or.inr hk
  · intro z hz
    have hm : z ∈ S.hocbfRegion (c ∘ Prod.snd) α 1 a := by
      intro i hi
      obtain rfl : i = 0 := by omega
      exact hz
    refine (h.sup_nonneg a le_rfl z hm).trans (iSup_mono fun u ↦ ?_)
    have hd : DifferentiableAt ℝ (c ∘ Prod.snd) (a, z) := h.chain.regular 0 Nat.one_pos a le_rfl z
    rw [hocbfValue_one_eq_bookValue S α hd, bookValue_one_autonomous]
  · exact fun z _ ↦ h.chain.last_ne_zero le_rfl z

end SafeAutonomyCBF.ControlAffineSystem
