module

public import Examples.UnicycleIntegral
public import Examples.IntegralBounds
public import ILeanSafeAutonomyCBF.HOCBF.IntegralSafety
public import ILeanSafeAutonomyCBF.HOCBF.AlongSolution
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! # Example 3.4. Continuous-time safety and force bounds

The distance to the centre is not differentiable at the centre. The proof
uses the three-level comparison only on an interval avoiding that point.
Continuity then rules out a first crossing of half the obstacle radius.
The hypotheses impose the corrected control inequality and the two bound
inequalities along a given solution. No optimizing controller is assumed.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Examples.IntegralBounds

namespace Examples.Unicycle

@[expose] public noncomputable section

/-- Direct angular acceleration and integrated force with bounds [l,h]. -/
def extension (M l h : ℝ) : IntegralExtension (sys M) ℝ ℝ ℝ Unit where
  aux := integrator
  direct := univ
  closed := isClosed_univ
  R := ContinuousLinearMap.inl ℝ ℝ ℝ
  J := ContinuousLinearMap.inr ℝ ℝ ℝ
  bounds := bounds l h
  admissible := fun _ _ _ _ ↦ mem_univ _

private theorem system_ext {S T : ControlAffineSystem Aug Input}
    (hf : S.f = T.f) (hg : S.g = T.g) (hu : S.inputs = T.inputs) : S = T := by
  cases S
  cases T
  congr

theorem system_eq (M l h : ℝ) : (extension M l h).system = augmented M := by
  apply system_ext
  · funext y
    exact Prod.ext (dynamics M y.1 (0, y.2)) rfl
  · funext y
    apply ContinuousLinearMap.ext
    intro u
    change ((sys M).g y.1 (u.1, 0), u.2) = ((0, 0, 0, 0, u.1), u.2)
    simp [sys]
  · exact Set.univ_prod_univ

theorem joint_input_iff (M l h r t : ℝ) {z : State} (hr : radius z ≠ 0) (s w ν : ℝ) :
    (w, ν) ∈ (extension M l h).inputs (margin r) unitGains 3 (t, z, s) ↔
      ν ∈ Icc (l - s) (h - s) ∧ 0 ≤ printed M r z (w, s) ν + omitted M z s := by
  change (_ ∈ (extension M l h).direct ×ˢ (bounds l h).inputs integrator (t, s) ∧
    0 ≤ (extension M l h).system.hocbfValue (lifted r) unitGains 3 (t, z, s) (w, ν)) ↔ _
  rw [system_eq, full_value M r hr, inputs]
  simp [extension]

variable {M r l h a d : ℝ} {k : Point → Input} {y : ℝ → Aug}

private theorem zero_row {b : Point → ℝ} {t f v : ℝ} {z : State}
    (hd : ∀ w ν, Along b (t, z, f) (1, flow z (f / M) w, ν) v) :
    (augmented M).timeLieG b (t, z, f) = 0 := by
  apply ContinuousLinearMap.ext
  rintro ⟨w, ν⟩
  have he := totalDerivative_closedLoop (S := augmented M) (fun _ ↦ (w, ν)) (hd w ν).diff
  rw [totalDerivative, closedLoop, augmented_dynamics, (hd w ν).eq] at he
  change v = fderiv ℝ b (t, z, f) (1, flow z (f / M) 0, 0) + _ at he
  rw [(hd 0 0).eq] at he
  exact (add_eq_left.mp he.symm)

private theorem on_segment (hy : IsSolutionFrom ((augmented M).closedLoop k) y a)
    (ha : y a ∈ (augmented M).hocbfRegion (lifted r) unitGains 3 a)
    (hc : ∀ t ∈ Icc a d, radius (y t).1 ≠ 0)
    (hu : ∀ t ∈ Icc a d, k (t, y t) ∈ (augmented M).hocbfInputs (lifted r) unitGains 3 (t, y t)) :
    ∀ t ∈ Icc a d, y t ∈ (augmented M).hocbfRegion (lifted r) unitGains 3 t := by
  refine hocbf_mem_on_of_sign (IsSolutionOn.mono (T := Ici a) hy Icc_subset_Ici_self)
    ha ?_ ?_ (fun _ _ _ hneg ↦ hneg.le) hu
  · intro i hi t ht
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · exact (((margin_along r (hc t ht) 0 0).fst (y t).2 (0 : ℝ)).snd t (1 : ℝ)).diff
    · exact (first_along M r (t := t) (force := (y t).2) (hc t ht) 0 0).diff
    · exact (second_along M r (t := t) (force := (y t).2) (hc t ht) 0 0).diff
  · intro i hi t ht
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact zero_row (v := rate (y t).1) fun w ν ↦
        ((margin_along r (hc t ht) ((y t).2 / M) w).fst (y t).2 ν).snd t (1 : ℝ)
    · exact zero_row (v := driftTwo (y t).1 + (y t).2 / M * N (y t).1 + rate (y t).1)
        (first_along M r (hc t ht))

/-- Local regularity away from the centre suffices on the full trajectory.
The input test is required only where the distance is differentiable. -/
theorem stays (hr : 0 < r) (hy : IsSolutionFrom ((augmented M).closedLoop k) y a)
    (ha : y a ∈ (augmented M).hocbfRegion (lifted r) unitGains 3 a)
    (hu : ∀ t ≥ a, radius (y t).1 ≠ 0 →
      k (t, y t) ∈ (augmented M).hocbfInputs (lifted r) unitGains 3 (t, y t)) :
    ∀ t ≥ a, y t ∈ (augmented M).hocbfRegion (lifted r) unitGains 3 t := by
  have hsafe {s : ℝ} (hs : a ≤ s) (hc : ∀ t ∈ Icc a s, radius (y t).1 ≠ 0) :=
    on_segment hy ha hc (fun t ht ↦ hu t ht.1 (hc t ht)) s (right_mem_Icc.mpr hs)
  intro t ht
  apply hsafe ht
  rintro e he hz
  let R (u : ℝ) := radius (y u).1
  have ha' : r ≤ R a := sub_nonneg.mp (show 0 ≤ margin r (y a).1 from ha 0 (by decide))
  have hR : ContinuousOn R (Icc a e) := by
    have hc : ContinuousOn y (Icc a e) :=
      fun s hs ↦ ((hy s hs.1).mono Icc_subset_Ici_self).continuousWithinAt
    exact radius_continuous.comp_continuousOn hc.fst
  have hh : ∀ s ∈ Icc a e, R s = 0 → ∃ b ∈ Icc a s, R b = r / 2 := by
    intro s hs hzero
    exact intermediate_value_Icc' hs.1 (hR.mono (Icc_subset_Icc le_rfl hs.2))
      (show r / 2 ∈ Icc (R s) (R a) from ⟨by linarith, by linarith⟩)
  have hc : IsClosed {s ∈ Icc a e | R s = r / 2} :=
    isClosed_Icc.isClosed_eq hR continuousOn_const
  have hcompact := isCompact_Icc.of_isClosed_subset hc (fun _ hs ↦ hs.1)
  obtain ⟨b, ⟨hb, hval⟩, hmin⟩ := hcompact.exists_isLeast (hh e (right_mem_Icc.mpr he.1) hz)
  have hn : ∀ s ∈ Icc a b, R s ≠ 0 := by
    intro s hs hzero
    obtain ⟨c, hc', heq⟩ := hh s ⟨hs.1, hs.2.trans hb.2⟩ hzero
    have hbs : b ≤ s := (hmin (show c ∈ {s ∈ Icc a e | R s = r / 2} from
      ⟨⟨hc'.1, (hc'.2.trans hs.2).trans hb.2⟩, heq⟩)).trans hc'.2
    have hsb := le_antisymm hs.2 hbs
    rw [hsb, hval] at hzero
    linarith
  have hfinal : r ≤ R b :=
    sub_nonneg.mp (show 0 ≤ margin r (y b).1 from hsafe hb.1 hn 0 (by decide))
  linarith

/-- The corrected constraint and the two force rows yield a genuine
trajectory of (3.11) satisfying (3.12) and (3.17). We use no global smoothness
of the circular distance and no assumption that the radius stays nonzero. -/
theorem project (hr : 0 < r) (hy : IsSolutionFrom ((augmented M).closedLoop k) y a)
    (ha : y a ∈ (augmented M).hocbfRegion (lifted r) unitGains 3 a)
    (hf : (y a).2 ∈ Icc l h)
    (hu : ∀ t ≥ a, k (t, y t) ∈ (extension M l h).inputs (margin r) unitGains 3 (t, y t)) :
    IsSolutionFrom ((sys M).closedLoop
      (liftedInput (extension M l h).R (extension M l h).J k y)) (fun t ↦ (y t).1) a ∧
    ∀ t ≥ a, r ≤ radius (y t).1 ∧ (y t).2 ∈ Icc l h := by
  let W := extension M l h
  have he : IsSolutionFrom (W.system.closedLoop k) y a := by
    rw [show W.system = augmented M from system_eq M l h]
    exact hy
  refine ⟨solutionOn_augment_fst (A := W.aux) (hUn := W.closed) he, ?_⟩
  have hz : IsSolutionFrom (integrator.closedLoop (auxFeedback k y)) (fun t ↦ (y t).2) a :=
    solutionOn_augment_snd (S := sys M) (A := W.aux) (R := W.R) (J := W.J)
      (hUn := W.closed) he
  have hInit : (y a).2 ∈ (bounds l h).region integrator a := by
    rw [AuxiliaryBounds.region_eq_box_of_one (fun _ ↦ rfl), box]
    exact hf
  intro t ht
  have hmain := stays hr hy ha (fun s hs _ ↦ by
    rw [← system_eq M l h]
    exact IntegralExtension.inputs_subset (hu s hs)) t ht
  have hb := (bounds_chain l h a).bounds (bounds_sign l h) hz hInit
    (fun s hs ↦ (hu s hs).1.2) t ht
  rw [box] at hb
  exact ⟨sub_nonneg.mp (show 0 ≤ margin r (y t).1 from hmain 0 (by decide)), hb⟩

end
end Examples.Unicycle
