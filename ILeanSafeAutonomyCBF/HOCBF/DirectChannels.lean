module

public import ILeanSafeAutonomyCBF.HOCBF.Integral

set_option linter.style.header false

/-!
# Preserving designated direct channels in an integral HOCBF

A linear combination of the original directions can omit columns. For each
designated physical direction we keep a lift through the *same* reconstruction
and test its coefficient on the actual augmented drift. These are structural
directions. Variation within the input domain needs a separate admissible step.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF

variable {E U Z N V κ ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup N] [NormedSpace ℝ N]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {S : ControlAffineSystem E U}

namespace IntegralExtension

open ControlAffineSystem

/-- Extra conditions for the direct directions of a fixed extension.
The order and lower rows are supplied by the integral certificate. -/
structure PreservesDirectChannels (W : IntegralExtension S Z N V ι)
    (b : E → ℝ) (d : κ → U) (lift : κ → N) (m : ℕ) : Prop where
  reconstruct : ∀ j, W.R (lift j) = d j
  leading : ∀ j, ∀ y : E × Z,
    W.system.lieG (W.system.iteratedLieF (b ∘ Prod.fst) (m - 1)) y (lift j, 0) ≠ 0

variable {W : IntegralExtension S Z N V ι} {b : E → ℝ} {α : ℕ → ℝ → ℝ}
  {d : κ → U} {lift : κ → N} {m i : ℕ} {a t : ℝ}

/-- Read the autonomous augmented coefficient using the time-dependent API. -/
theorem directRow_eq (W : IntegralExtension S Z N V ι) (b : E → ℝ) (m : ℕ)
    (t : ℝ) (y : E × Z) (n : N) :
    W.system.lieG (W.system.iteratedLieF (b ∘ Prod.fst) (m - 1)) y (n, 0) =
      W.system.timeLieG (W.system.iteratedTotalF (integralOutput b) (m - 1)) (t, y) (n, 0) := by
  rw [show integralOutput b (Z := Z) = (b ∘ Prod.fst) ∘ Prod.snd from rfl,
    iteratedTotalF_autonomous]
  rfl

/-- Changing a direct decision changes only the designated physical input.
No assumption of surjectivity onto the entire ambient input space is needed. -/
theorem PreservesDirectChannels.reconstruct_add (h : W.PreservesDirectChannels b d lift m)
    (j : κ) (n : N) (z : Z) (c : ℝ) :
    W.R (n + c • lift j) + W.J z = W.R n + W.J z + c • d j := by
  rw [map_add, map_smul, h.reconstruct, add_right_comm]

/-- Each lifted direction has degree m on the full augmented state space.
Differentiability and vanishing of lower rows follow from the common chain. -/
theorem PreservesDirectChannels.channelDegree (h : W.PreservesDirectChannels b d lift m)
    (hc : W.IsIHOCBFWith b α m a) (j : κ) :
    W.system.HasChannelDegreeOn (b ∘ Prod.fst) univ (lift j, 0) m := by
  have ht : W.system.HasTimeRelativeDegreeOn ((b ∘ Prod.fst) ∘ Prod.snd)
      (Ici a ×ˢ univ) m := hc.chain.degree
  have hd := hasTimeRelativeDegreeOn_autonomous_iff.mp ht
  have hy (y : E × Z) : y ∈ Prod.snd '' (Ici a ×ˢ (univ : Set (E × Z))) :=
    ⟨(a, y), ⟨le_rfl, mem_univ _⟩, rfl⟩
  refine ⟨univ_nonempty, hd.pos, fun k hk y _ ↦ hd.smooth k hk y (hy y),
    ?_, fun y _ ↦ h.leading j y⟩
  intro k hk y _
  rw [hd.lower k hk y (hy y)]
  rfl

/-- The recursive input row first detects the lift at exactly the last level. -/
theorem PreservesDirectChannels.recursive_ne_zero_iff
    (h : W.PreservesDirectChannels b d lift m) (hc : W.IsIHOCBFWith b α m a)
    (j : κ) (ht : a ≤ t) (y : E × Z) (hi : i < m) :
    W.system.timeLieG (W.system.hocbfPsi (integralOutput b) α i) (t, y) (lift j, 0) ≠ 0 ↔
      i + 1 = m := by
  constructor
  · intro hne
    exact le_antisymm hi (le_of_not_gt fun hlt ↦ hne (by rw [hc.chain.lower i hlt t ht y]; rfl))
  · intro he
    rw [show i = m - 1 by omega, hc.chain.last t ht y, ← directRow_eq]
    exact h.leading j y

/-- Distinct scalar perturbations give distinct actual terminal values.
This compares ambient decisions, without asserting feasibility. -/
theorem PreservesDirectChannels.value_ne (h : W.PreservesDirectChannels b d lift m)
    (hc : W.IsIHOCBFWith b α m a) (j : κ) (ht : a ≤ t) (y : E × Z)
    (n : N) (v : V) {c c' : ℝ} (hne : c ≠ c') :
    W.system.hocbfValue (integralOutput b) α m (t, y) (n + c • lift j, v) ≠
      W.system.hocbfValue (integralOutput b) α m (t, y) (n + c' • lift j, v) := by
  have hn := (h.recursive_ne_zero_iff hc j ht y (Nat.sub_lt hc.chain.degree.pos Nat.one_pos)).mpr
    (Nat.sub_add_cancel hc.chain.degree.pos)
  have he (s : ℝ) : (n + s • lift j, v) = (n, v) + s • (lift j, (0 : V)) := by
    simp
  simp only [hocbfValue, he, map_add, map_smul, smul_eq_mul, ne_eq, add_right_inj]
  exact fun eq ↦ hne (mul_right_cancel₀ hn eq)

/-- Varying a direct input with a fixed auxiliary command is meaningful on
the domain of (3.19) if the direct domain permits a nontrivial step. -/
theorem PreservesDirectChannels.exists_domain_variation
    (h : W.PreservesDirectChannels b d lift m) (hc : W.IsIHOCBFWith b α m a)
    (j : κ) (ht : a ≤ t) (y : E × Z) {n : N} {v : V}
    (hw : (n, v) ∈ W.domain (t, y))
    (hstep : ∃ c : ℝ, c ≠ 0 ∧ n + c • lift j ∈ W.direct) :
    ∃ c : ℝ, (n + c • lift j, v) ∈ W.domain (t, y) ∧
      W.system.hocbfValue (integralOutput b) α m (t, y) (n + c • lift j, v) ≠
        W.system.hocbfValue (integralOutput b) α m (t, y) (n, v) := by
  obtain ⟨c, hne, hn⟩ := hstep
  exact ⟨c, ⟨hn, hw.2⟩, by simpa using h.value_ne hc j ht y n v hne⟩

end IntegralExtension

namespace ControlAffineSystem

/-- Strengthening of Definition 3.5. The lift and all column checks refer
to the very extension witnessing the order, reconstruction and certificate. -/
def IsChannelPreservingIHOCBF (S : ControlAffineSystem E U)
    (Z N V : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {κ ι : Type*} [Fintype κ] [Fintype ι]
    (b : E → ℝ) (D : Set E) (dirs : κ ⊕ ι → U) (m : ℕ) (a : ℝ) : Prop :=
  ∃ (r : κ ⊕ ι → ℕ) (W : IntegralExtension S Z N V ι) (α : ℕ → ℝ → ℝ) (lift : κ → N),
    S.HasRelativeDegreeSetOn b D dirs r ∧ IsGreatest (range r) m ∧
    (∀ j, r (.inl j) = m) ∧ (∀ j, r (.inr j) + W.bounds.order j = m) ∧
    (∃ c : κ → N → ℝ, ∀ n, W.R n = ∑ j, c j n • dirs (.inl j)) ∧
    (∀ z, W.J z = ∑ j, W.bounds.coord j z • dirs (.inr j)) ∧
    W.IsIHOCBFWith b α m a ∧ W.PreservesDirectChannels b (fun j ↦ dirs (.inl j)) lift m

/-- Forget the channel evidence, keeping the original witnesses unchanged. -/
theorem IsChannelPreservingIHOCBF.toIsIHOCBF [Fintype κ] [Fintype ι]
    {b : E → ℝ} {D : Set E} {dirs : κ ⊕ ι → U} {m : ℕ} {a : ℝ}
    (h : S.IsChannelPreservingIHOCBF Z N V b D dirs m a) :
    S.IsIHOCBF Z N V b D dirs m a := by
  obtain ⟨r, W, α, _, hd, hm, ho, hi, hr, hj, hc, _⟩ := h
  exact ⟨r, W, α, hd, hm, ho, hi, hr, hj, hc⟩

end ControlAffineSystem
end SafeAutonomyCBF
