module

public import ILeanSafeAutonomyCBF.EventDriven.HighJet

set_option linter.style.header false

@[expose] public noncomputable section

open Set SafeAutonomyCBF.ModelMatching

namespace SafeAutonomyCBF.EventDriven

variable {E U ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {m : ℕ} {P : HighData E U ι κ m}

/-- A synchronized state with vanishing error jet witnesses nonemptiness
when every constrained level is safe there. This is a point in the search
domain, with no assertion that the physical derivatives reset to zero. -/
theorem HighData.points_nonempty (hm : 0 < m) (hx : P.center ∈ P.X)
    (hsafe : P.Safe (P.center, 0)) (hs : ∀ i, 0 ≤ P.s i) (hw : ∀ i, 0 ≤ P.w i)
    (hv : ∀ k, 0 < k → k ≤ m → ∀ i, 0 ≤ P.v k i) :
    P.points.Nonempty := by
  refine ⟨((P.center, 0), 0), mem_modelBox_iff.mpr ⟨hx, fun i ↦ ?_⟩,
    fun i ↦ ?_, fun k hk i ↦ ?_, hsafe, fun i ↦ ?_⟩
  · simpa using hs i
  · simpa [errorZero, hm] using hw i
  · simpa using hv k.val hk k.isLt.le i
  · simpa using hv m hm le_rfl i

/-- The domain in (7.23) is a closed restriction of the product of the model
box and the error boxes of orders zero through m. Compactness of the boxes
must be checked separately when only partial measurements are available. -/
theorem HighData.points_compact (hm : 0 < m)
    (hy : IsCompact (modelBox P.c P.X P.center P.s))
    (hw : IsCompact {e : E | ∀ i, |P.c i e| ≤ P.w i})
    (hv : ∀ k, 0 < k → k ≤ m → IsCompact {d : E | ∀ i, |P.c i d| ≤ P.v k i})
    (hlevel : ∀ i < m, Continuous (P.level i)) :
    IsCompact P.points := by
  let B (k : Fin m) : Set E := if k.val = 0 then {e | ∀ i, |P.c i e| ≤ P.w i}
    else {d | ∀ i, |P.c i d| ≤ P.v k.val i}
  have hB (k : Fin m) : IsCompact (B k) := by
    unfold B
    split
    · exact hw
    · exact hv k.val (Nat.pos_of_ne_zero ‹_›) k.isLt.le
  have safe : IsClosed {p : Jet E m × E | P.Safe p.1} := by
    simp only [HighData.Safe, ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun hi ↦
      isClosed_le continuous_const ((hlevel i hi).comp continuous_fst)
  have hbox := (hy.prod (isCompact_pi_infinite hB)).prod (hv m hm le_rfl)
  convert hbox.inter_right safe using 1
  ext p
  simp only [HighData.points, mem_ofPred_eq, mem_inter_iff, mem_prod]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    refine ⟨⟨⟨h₁, fun k ↦ ?_⟩, h₅⟩, h₄⟩
    by_cases hk : k.val = 0
    · have he : k = ⟨0, hm⟩ := Fin.ext hk
      simpa [he, B, errorZero, hm] using h₂
    · simpa [B, hk] using h₃ k (Nat.pos_of_ne_zero hk)
  · rintro ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
    refine ⟨h₁, ?_, fun k hk ↦ ?_, h₄, h₃⟩
    · simpa [B, errorZero, hm] using h₂ ⟨0, hm⟩
    · simpa [B, hk.ne'] using h₂ k

/-- All extrema in (7.24)–(7.28) exist on a nonempty compact domain if
the four scalar terms and every input column are continuous there. The
minimizers of distinct terms need not be the same point. -/
theorem HighExact.exists_of_compact (hn : P.points.Nonempty) (hc : IsCompact P.points)
    (hf : ContinuousOn P.drift P.points) (hk : ContinuousOn P.comparison P.points)
    (hd : ContinuousOn P.noise P.points) (hr : ContinuousOn P.remainder P.points)
    (hg : ∀ i, ContinuousOn (P.col i) P.points) :
    ∃ (R : Envelope κ) (r : ℝ), HighExact P R r := by
  obtain ⟨f, h₁⟩ := (hc.image_of_continuousOn hf).exists_isLeast (hn.image _)
  obtain ⟨k, h₂⟩ := (hc.image_of_continuousOn hk).exists_isLeast (hn.image _)
  obtain ⟨d, h₃⟩ := (hc.image_of_continuousOn hd).exists_isLeast (hn.image _)
  obtain ⟨r, h₄⟩ := (hc.image_of_continuousOn hr).exists_isLeast (hn.image _)
  choose lo h₅ using fun i ↦ (hc.image_of_continuousOn (hg i)).exists_isLeast (hn.image _)
  choose hi h₆ using fun i ↦ (hc.image_of_continuousOn (hg i)).exists_isGreatest (hn.image _)
  exact ⟨⟨f, k, d, lo, hi⟩, r, h₁, h₂, h₃, h₄, h₅, h₆⟩

end SafeAutonomyCBF.EventDriven
