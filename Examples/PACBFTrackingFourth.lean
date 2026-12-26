module

public import ILeanSafeAutonomyCBF.Adaptive.RelaxationTracking
import ILeanSafeAutonomyCBF.HOCBF.Expansion
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Fourth-order PACBF auxiliary integrator

The auxiliary output is constrained by its own HOCBF. The tracking CLF
only monitors the last error, even when this entire hard chain holds.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace Examples.PACBFTrackingFourth

@[expose] public noncomputable section

abbrev State := (ℝ × ℝ) × (ℝ × ℝ)

def first := ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)
def second := ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)
def coord (j : Fin 4) : State →L[ℝ] ℝ :=
  let l := ContinuousLinearMap.fst ℝ ℝ ℝ
  let r := ContinuousLinearMap.snd ℝ ℝ ℝ
  match j.val with
  | 0 => l.comp first
  | 1 => r.comp first
  | 2 => l.comp second
  | _ => r.comp second

def shift : State →L[ℝ] State :=
  ((coord 1).prod (coord 2)).prod ((coord 3).prod (0 : State →L[ℝ] ℝ))

def block : ControlAffineSystem State ℝ where
  f := shift
  g _ := (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)
  inputs := univ
  closed_inputs := isClosed_univ
  drift_lip := shift.lipschitzWith.locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

theorem normal_block (z : State) : RACBF.NormalAt block (fun j ↦ coord j) z := by
  refine ⟨fun j ↦ (coord j).differentiableAt, ?_, ?_⟩
  · intro j ν
    rw [(coord j.castSucc).hasFDerivAt.fderiv]
    fin_cases j
    · exact add_zero z.1.2
    · exact add_zero z.2.1
    · exact add_zero z.2.2
  · intro ν
    rw [(coord (Fin.last 3)).hasFDerivAt.fderiv]
    exact zero_add ν

abbrev position : State → ℝ := coord 0
abbrev gains : ℕ → ℝ → ℝ := fun _ ↦ id

/-- The four raw drift iterates are exactly the four normal coordinates. -/
theorem drift (i : ℕ) (hi : i < 4) : block.iteratedLieF position i = coord ⟨i, hi⟩ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iteratedLieF_succ, ih (by omega)]
    funext z
    rw [lieF, (coord _).hasFDerivAt.fderiv]
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    all_goals rfl

theorem leading (z : State) (ν : ℝ) :
    block.lieG (block.iteratedLieF position 3) z ν = ν := by
  rw [drift 3 (by decide), lieG, (coord _).hasFDerivAt.fderiv]
  rfl

theorem degree : block.HasRelativeDegreeOn position univ 4 := by
  refine ⟨univ_nonempty, by decide, ?_, ?_, ?_⟩
  · intro i hi z _
    rw [drift i hi]
    exact (coord _).differentiableAt
  · intro i hi z _
    rw [drift i (by omega), lieG, (coord _).hasFDerivAt.fderiv]
    apply ContinuousLinearMap.ext
    intro ν
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    all_goals rfl
  · intro z _ he
    have h := leading z 1
    rw [show block.lieG (block.iteratedLieF position 3) z = 0 from he] at h
    exact zero_ne_one h

/-- With identity gains each autonomous step applies the drift plus identity. -/
def level : ℕ → State →L[ℝ] ℝ
  | 0 => coord 0
  | i + 1 => (level i).comp shift + level i

theorem levels (i : ℕ) :
    block.hocbfPsi (position ∘ Prod.snd) gains i = (level i) ∘ Prod.snd := by
  rw [hocbfPsi_autonomous]
  suffices h : block.autonomousPsi position gains i = level i by rw [h]
  induction i with
  | zero => rfl
  | succ i ih =>
    funext z
    change block.lieF (block.autonomousPsi position gains i) z +
      block.autonomousPsi position gains i z = _
    rw [ih, lieF, (level i).hasFDerivAt.fderiv]
    rfl

theorem level_values (z : State) :
    level 0 z = z.1.1 ∧
    level 1 z = z.1.1 + z.1.2 ∧
    level 2 z = z.1.1 + 2 * z.1.2 + z.2.1 ∧
    level 3 z = z.1.1 + 3 * z.1.2 + 3 * z.2.1 + z.2.2 ∧
    level 4 z = z.1.1 + 4 * z.1.2 + 6 * z.2.1 + 4 * z.2.2 := by
  simp [level, shift, coord, first, second]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem chain : block.HasHOCBFChain (position ∘ Prod.snd) gains 4 0 := by
  refine ⟨?_, fun _ _ _ ↦ contDiff_snd.fst.fst.contDiffAt, ?_, ?_, ?_, ?_⟩
  · exact hasTimeRelativeDegreeOn_autonomous_iff.mpr (degree.mono (subset_univ _)
      ((nonempty_Ici.prod univ_nonempty).image _))
  · intro i _
    exact Or.inr ⟨⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩, strictMono_id.strictMonoOn _, rfl⟩,
      differentiable_id.differentiableOn⟩
  · intro i _ t _ z
    rw [levels]
    exact (level i).differentiableAt.comp (t, z) differentiableAt_snd
  · intro i hi t _ z
    rw [levels]
    change block.lieG (level i) z = 0
    rw [lieG, (level i).hasFDerivAt.fderiv]
    apply ContinuousLinearMap.ext
    intro ν
    change level i ((0, 0), (0, ν)) = 0
    obtain ⟨h₀,h₁,h₂,_⟩ := level_values ((0, 0), (0, ν))
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    all_goals simp [h₀, h₁, h₂]
  · intro t _ z
    rw [levels, iteratedTotalF_autonomous]
    apply ContinuousLinearMap.ext
    intro ν
    change block.lieG (level 3) z ν = block.lieG (block.iteratedLieF position 3) z ν
    rw [leading, lieG, (level 3).hasFDerivAt.fderiv]
    change level 3 ((0, 0), (0, ν)) = ν
    simp [(level_values ((0, 0), (0, ν))).2.2.2.1]

theorem certificate : block.IsHOCBFWith (position ∘ Prod.snd) gains 4 0 :=
  isHOCBFWith_of_inputs chain fun _ ht z _ ↦ PACBF.auxInputs_nonempty chain rfl ht z

theorem value (t : ℝ) (z : State) (ν : ℝ) :
    block.hocbfValue (position ∘ Prod.snd) gains 4 (t, z) ν =
      z.1.1 + 4 * z.1.2 + 6 * z.2.1 + 4 * z.2.2 + ν := by
  rw [hocbfValue, levels, levels]
  change level 4 z + block.lieG (level 3) z ν = _
  rw [(level_values z).2.2.2.2, lieG, (level 3).hasFDerivAt.fderiv]
  change _ + level 3 ((0, 0), (0, ν)) = _
  simp [(level_values ((0, 0), (0, ν))).2.2.2.1]

end

end Examples.PACBFTrackingFourth
