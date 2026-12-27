module

public import ILeanSafeAutonomyCBF.EventDriven.Extrema

set_option linter.style.header false

/-!
# Pairwise and joint search sets in (7.32)

Each agent supplies a model state, a state error and a velocity error.
The ego triple is shared across every projection. A point is admissible
for a pair only if its reconstructed physical states also pass the barrier.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.EventDriven

variable {E ι I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The three coordinate boxes of a single agent, without a safety predicate. -/
structure AgentBox (E ι : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  c : ι → E →L[ℝ] ℝ
  X : Set E
  center : E
  w : ι → ℝ
  v : ι → ℝ
  s : ι → ℝ

def AgentBox.samples (A : AgentBox E ι) : Set (E × E × E) :=
  {p | p.1 ∈ modelBox A.c A.X A.center A.s ∧
    (∀ i, |A.c i p.2.1| ≤ A.w i) ∧ ∀ i, |A.c i p.2.2| ≤ A.v i}

/-- One six-block domain. The two model states need not coincide with the
two physical states on which the barrier is evaluated. -/
def pairPoints (A B : AgentBox E ι) (b : E × E → ℝ) : Set ((E × E × E) × E × E × E) :=
  {p | p.1 ∈ A.samples ∧ p.2 ∈ B.samples ∧
    0 ≤ b (p.1.1 + p.1.2.1, p.2.1 + p.2.2.1)}

/-- Bundle two agents for the single-output robust bounds of §7.2.1. -/
def pairCell (A B : AgentBox E ι) (b : E × E → ℝ) : Cell (E × E) (ι ⊕ ι) where
  c := Sum.elim (fun i ↦ (A.c i).comp (ContinuousLinearMap.fst ℝ E E))
    (fun i ↦ (B.c i).comp (ContinuousLinearMap.snd ℝ E E))
  X := A.X ×ˢ B.X
  center := (A.center, B.center)
  w := Sum.elim A.w B.w
  v := Sum.elim A.v B.v
  s := Sum.elim A.s B.s
  b := b

/-- Regroup the six blocks into model, error and rate pairs. -/
def packPair (p q : E × E × E) : (E × E) × (E × E) × (E × E) :=
  ((p.1, q.1), (p.2.1, q.2.1), (p.2.2, q.2.2))

/-- The regrouping preserves all faces and the reconstructed safety constraint. -/
theorem packPair_mem_iff {A B : AgentBox E ι} {b : E × E → ℝ} {p q : E × E × E} :
    packPair p q ∈ (pairCell A B b).points ↔ (p, q) ∈ pairPoints A B b := by
  simp only [Cell.points, pairCell, packPair, pairPoints, AgentBox.samples, modelBox,
    mem_ofPred_eq, mem_prod, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Prod.mk_add_mk]
  tauto

/-- One ego triple plus one triple per neighbor. With no neighbors the
ego constraints still apply. -/
def jointPoints (A : AgentBox E ι) (B : I → AgentBox E ι) (b : I → E × E → ℝ) :
    Set ((E × E × E) × (I → E × E × E)) :=
  {p | p.1 ∈ A.samples ∧ ∀ i, (p.1, p.2 i) ∈ pairPoints A (B i) (b i)}

variable {A : AgentBox E ι} {B : I → AgentBox E ι} {b : I → E × E → ℝ}

/-- Only the neighbor triples can be chosen independently. -/
theorem jointPoints_nonempty_iff :
    (jointPoints A B b).Nonempty ↔
      ∃ p ∈ A.samples, ∀ i, ∃ q, (p, q) ∈ pairPoints A (B i) (b i) := by
  constructor
  · exact fun ⟨z, hz, hall⟩ ↦ ⟨z.1, hz, fun i ↦ ⟨z.2 i, hall i⟩⟩
  · rintro ⟨p, hp, hall⟩
    choose q hq using hall
    exact ⟨(p, q), hp, hq⟩

/-- Safe centers and admissible boxes yield a joint search point. This
does not assert that actual velocity errors vanish at a reset. -/
theorem jointPoints_sync (ha : (A.center, 0, 0) ∈ A.samples)
    (hn : ∀ i, ((B i).center, 0, 0) ∈ (B i).samples)
    (hs : ∀ i, 0 ≤ b i (A.center, (B i).center)) :
    ((A.center, 0, 0), fun i ↦ ((B i).center, 0, 0)) ∈ jointPoints A B b := by
  exact ⟨ha, fun i ↦ ⟨ha, hn i, by simpa using hs i⟩⟩

/-- Complete finite coordinates reduce compactness to three ordinary boxes. -/
theorem AgentBox.samples_compact [Finite ι] (e : E ≃L[ℝ] (ι → ℝ))
    (he : ∀ z i, e z i = A.c i z) (hx : IsClosed A.X) : IsCompact A.samples := by
  let C : Cell E ι := ⟨A.c, A.X, A.center, A.w, A.v, A.s, fun _ ↦ 0⟩
  have eq : A.samples = C.points := by
    ext
    simp only [AgentBox.samples, Cell.points, C, mem_ofPred_eq, le_refl, true_and]
  rw [eq]
  exact Cell.points_compact e he hx continuous_const

/-- Compact pair domains lift to the existing extrema construction. -/
theorem pairCell_compact {N : AgentBox E ι} {g : E × E → ℝ}
    (ha : IsCompact A.samples) (hn : IsCompact N.samples) (hg : Continuous g) :
    IsCompact (pairCell A N g).points := by
  have hc : IsCompact (pairPoints A N g) := by
    have hs : IsClosed {z : (E × E × E) × E × E × E |
        0 ≤ g (z.1.1 + z.1.2.1, z.2.1 + z.2.2.1)} :=
      isClosed_le continuous_const (hg.comp ((continuous_fst.fst.add
        continuous_fst.snd.fst).prodMk (continuous_snd.fst.add continuous_snd.snd.fst)))
    convert (ha.prod hn).inter_right hs using 1
    ext
    simp only [pairPoints, mem_ofPred_eq, mem_inter_iff, mem_prod, and_assoc]
  let f : (E × E × E) × E × E × E → (E × E) × (E × E) × (E × E) :=
    fun z ↦ packPair z.1 z.2
  have hf : Continuous f := (continuous_fst.fst.prodMk continuous_snd.fst).prodMk
    ((continuous_fst.snd.fst.prodMk continuous_snd.snd.fst).prodMk
      (continuous_fst.snd.snd.prodMk continuous_snd.snd.snd))
  have eq : (pairCell A N g).points = f '' pairPoints A N g := by
    ext ⟨⟨y, z⟩, ⟨d, e⟩, ⟨r, s⟩⟩
    exact ⟨fun h ↦ ⟨((y, d, r), z, e, s), packPair_mem_iff.mp h, rfl⟩,
      by rintro ⟨p, hp, h⟩; exact h ▸ packPair_mem_iff.mpr hp⟩
  rw [eq]
  exact hc.image hf

/-- The joint domain is a closed restriction of the product of sample boxes. -/
theorem jointPoints_compact (ha : IsCompact A.samples) (hn : ∀ i, IsCompact (B i).samples)
    (hg : ∀ i, Continuous (b i)) : IsCompact (jointPoints A B b) := by
  have hc : IsCompact (univ.pi fun i ↦ (B i).samples) := isCompact_univ_pi hn
  have hs : IsClosed (⋂ i, {z : (E × E × E) × (I → E × E × E) |
      0 ≤ b i (z.1.1 + z.1.2.1, (z.2 i).1 + (z.2 i).2.1)}) := by
    refine isClosed_iInter fun i ↦ ?_
    have hi : Continuous (fun z : (E × E × E) × (I → E × E × E) ↦ z.2 i) :=
      (continuous_apply i).comp continuous_snd
    exact isClosed_le continuous_const ((hg i).comp
      ((continuous_fst.fst.add continuous_fst.snd.fst).prodMk (hi.fst.add hi.snd.fst)))
  convert (ha.prod hc).inter_right hs using 1
  ext z
  simp only [jointPoints, pairPoints, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ_pi,
    mem_iInter, forall_and]
  tauto

end SafeAutonomyCBF.EventDriven
