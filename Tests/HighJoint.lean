module

import all Tests.HighProgram
import ILeanSafeAutonomyCBF.EventDriven.HighRow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Strict conservatism in the high-order event row

For x′ = v and v′ = −2v + u, the identity gains give ψ₁ = x + v.
The search fixes x = 2 and allows −1 ≤ v ≤ 1 with zero error. This
isolates the loss due to using different velocities in the scalar minima.
Zero error radii are used only for this comparison of rows at an event.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.EventDriven SafeAutonomyCBF.ControlAffineSystem
open HighProgramTests (E box coord last zero_of_coords)

namespace HighJointTests

noncomputable section

def damped : ControlAffineSystem E ℝ where
  f z := (z.2, -2 * z.2)
  g _ := ContinuousLinearMap.inr ℝ ℝ ℝ
  inputs := box.inputs
  closed_inputs := box.isClosed_inputs
  drift_lip := (LipschitzWith.prod_snd.prodMk
    ((lipschitzWith_smul (β := ℝ) (-2 : ℝ)).comp LipschitzWith.prod_snd)).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def D : HighData E ℝ Bool Unit 2 :=
  { HighProgramTests.data 2 with
    A := damped
    center := (2, 0)
    s := fun i ↦ if i then 1 else 0 }

def q (v : ℝ) : Jet E 2 × E := (((2, v), 0), 0)

def R : Envelope Unit := ⟨-2, 1, 0, fun _ ↦ 1, fun _ ↦ 1⟩

theorem search {p : Jet E 2 × E} :
    p ∈ D.points ↔ ∃ v ∈ Icc (-1 : ℝ) 1, p = q v := by
  constructor
  · rintro ⟨hy, he, hd, _, hv⟩
    have hbox := (mem_modelBox_iff.mp hy).2
    have hx : p.1.1.1 = 2 := sub_eq_zero.mp (abs_nonpos_iff.mp (hbox false))
    have hvel : |p.1.1.2 - 0| ≤ 1 := hbox true
    rw [sub_zero] at hvel
    have he' : p.1.2 = 0 := by
      funext i
      fin_cases i
      · exact zero_of_coords he
      · exact zero_of_coords (hd 1 (by decide))
    exact ⟨_, abs_le.mp hvel, Prod.ext (Prod.ext (Prod.ext hx rfl) he') (zero_of_coords hv)⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨mem_modelBox_iff.mpr ⟨mem_univ _, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rintro (_ | _)
      · change |(2 : ℝ) - 2| ≤ 0
        norm_num
      · change |v - 0| ≤ 1
        exact (sub_zero v).symm ▸ abs_le.mpr hv
    · simp [D, HighProgramTests.data, q, errorZero]
    · simp [D, HighProgramTests.data, q]
    · intro i hi
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · change 0 ≤ (2 : ℝ) + 0
        norm_num
      · change 0 ≤ v + 0 + (2 + 0)
        linarith [hv.1]
    · simp [D, HighProgramTests.data, q]

theorem point {v : ℝ} (hv : v ∈ Icc (-1 : ℝ) 1) : q v ∈ D.points :=
  search.mpr ⟨v, hv, rfl⟩

theorem root (v : ℝ) : (fun y ↦ D.b (y + errorZero (q v).1)) = Prod.fst := by
  funext y
  simp [D, HighProgramTests.data, q, errorZero]

theorem velocity : damped.lieF Prod.fst = Prod.snd := by
  funext z
  rw [lieF, fderiv_fst]
  rfl

theorem drift (v : ℝ) : D.drift (q v) = -2 * v := by
  rw [HighData.drift, root]
  change damped.lieF (damped.lieF Prod.fst) (2, v) = _
  rw [velocity, lieF, fderiv_snd]
  rfl

theorem gradient (v : ℝ) : D.grad (q v).1 = last := last.hasFDerivAt.fderiv

theorem remainder (v : ℝ) : D.remainder (q v) = v := by
  rw [HighData.remainder, drift, gradient]
  change -2 * v + 0 + (v + 0) - -2 * v = v
  ring

theorem comparison (v : ℝ) : D.comparison (q v) = 2 + v := by
  change v + 0 + (2 + 0) = 2 + v
  ring

theorem noise (v : ℝ) : D.noise (q v) = 0 := map_zero _

theorem col (v : ℝ) (i : Unit) : D.col i (q v) = 1 := by
  rw [HighData.col, gradient]
  change (1 : ℝ) + 0 + (0 + 0) = 1
  norm_num

theorem exact_bounds : HighExact D R (-1) := by
  have hp := point (show (1 : ℝ) ∈ Icc (-1) 1 by norm_num)
  have hn := point (show (-1 : ℝ) ∈ Icc (-1) 1 by norm_num)
  refine ⟨⟨⟨_, hp, ?_⟩, ?_⟩, ⟨⟨_, hn, ?_⟩, ?_⟩, ⟨⟨_, hp, noise _⟩, ?_⟩,
    ⟨⟨_, hn, remainder _⟩, ?_⟩, fun i ↦ ⟨⟨_, hp, col _ i⟩, ?_⟩,
    fun i ↦ ⟨⟨_, hp, col _ i⟩, ?_⟩⟩
  · norm_num [drift, R]
  · rintro _ ⟨p, h, rfl⟩
    obtain ⟨v, hv, rfl⟩ := search.mp h
    rw [drift]
    change -2 ≤ -2 * v
    linarith [hv.2]
  · norm_num [comparison, R]
  · rintro _ ⟨p, h, rfl⟩
    obtain ⟨v, hv, rfl⟩ := search.mp h
    rw [comparison]
    change 1 ≤ 2 + v
    linarith [hv.1]
  · rintro _ ⟨p, h, rfl⟩
    obtain ⟨v, _, rfl⟩ := search.mp h
    exact (noise v).ge
  · rintro _ ⟨p, h, rfl⟩
    obtain ⟨v, hv, rfl⟩ := search.mp h
    rw [remainder]
    exact hv.1
  · rintro _ ⟨p, h, rfl⟩
    obtain ⟨v, _, rfl⟩ := search.mp h
    exact (col v i).ge
  · rintro _ ⟨p, h, rfl⟩
    obtain ⟨v, _, rfl⟩ := search.mp h
    exact (col v i).le

theorem base (v : ℝ) : D.base (q v) = 2 := by
  rw [HighData.base, drift, remainder, comparison, noise]
  ring

theorem joint : IsLeast (D.base '' D.points) 2 := by
  refine ⟨⟨q 0, point (by norm_num), base 0⟩, ?_⟩
  rintro _ ⟨p, h, rfl⟩
  obtain ⟨v, _, rfl⟩ := search.mp h
  exact (base v).ge

theorem no_common_witness :
    ¬ ∃ p ∈ D.points, D.drift p = R.f ∧ D.remainder p = -1 ∧
      D.comparison p = R.k ∧ D.noise p = R.d := by
  rw [← exact_bounds.sum_eq_joint_iff joint]
  norm_num [R]

/-- The lower recursion is valid for every input on the entire search box. -/
theorem consistent (v u : ℝ) : D.Consistent (q v).1 u (q v).2 := by
  let y := ContinuousLinearMap.fst ℝ E (Fin 2 → E)
  let e := ContinuousLinearMap.snd ℝ E (Fin 2 → E)
  let z : (Fin 2 → E) →L[ℝ] E := ContinuousLinearMap.proj 0
  let L := (coord false).comp y + (coord false).comp (z.comp e)
  have he : D.level 0 = L := rfl
  refine ⟨rfl, ?_, ?_⟩
  · intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact L.differentiableAt
    · exact last.differentiableAt
  · intro i hi
    obtain rfl : i = 0 := by omega
    rw [he, L.hasFDerivAt.fderiv]
    change v + 0 + (2 + 0) = v + 0 + 0 + (0 + 0 + 0) + (2 + 0)
    simp

/-- The frozen coefficient identities hold in this example. Thus expansion
error does not account for the gap between the rows. -/
theorem terminal (v u : ℝ) :
    D.terminal (q v).1 (command D.dir (fun _ ↦ u)) (q v).2 = 2 + u := by
  have hd : D.highest (q v).1 = fderiv ℝ D.b ((q v).1.1 + errorZero (q v).1) := by
    rw [HighData.highest, gradient, show D.b = Prod.fst from rfl, fderiv_fst]
    apply ContinuousLinearMap.ext
    intro z
    change 0 + z.1 + (0 + 0) = z.1
    simp
  have hc (i : Unit) : D.frozenCol i (q v) = 1 := by
    rw [HighData.frozenCol, root]
    change damped.lieG (damped.lieF Prod.fst) (2, v) 1 = 1
    rw [velocity, lieG, fderiv_snd]
    rfl
  rw [D.frozen_expansion _ _ hd (fun i ↦ (col v i).trans (hc i).symm), drift,
    remainder, comparison, ← hd, Fintype.sum_unique, hc]
  change -2 * v + v + (2 + v) + D.noise (q v) + 1 * u = 2 + u
  rw [noise]
  ring

theorem thresholds (u : ℝ) :
    (0 ≤ (R.withRemainder (-1)).row (fun _ ↦ u) ↔ 2 ≤ u) ∧
    (0 ≤ Robust.robustRow 2 R.lo R.hi (fun _ ↦ u) ↔ -2 ≤ u) := by
  norm_num [R, Envelope.withRemainder, Envelope.row, Robust.robustRow, Robust.signedTerm]
  constructor <;> intro h <;> linarith

/-- The zero input belongs to the physical box and is lost only by splitting. -/
theorem strict_gap :
    (0 : ℝ) ∈ damped.inputs ∧
    (R.withRemainder (-1)).row (fun _ ↦ 0) = -2 ∧
    Robust.robustRow 2 R.lo R.hi (fun _ ↦ 0) = 2 := by
  change 0 ∈ box.inputs ∧ _ ∧ _
  norm_num [box, R, Envelope.withRemainder, Envelope.row, Robust.robustRow, Robust.signedTerm]

end

end HighJointTests
