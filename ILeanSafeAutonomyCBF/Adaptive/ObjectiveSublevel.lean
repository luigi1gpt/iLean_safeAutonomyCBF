module

public import ILeanSafeAutonomyCBF.Adaptive.Objective
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-!
# Compact sublevels of the normalized PACBF objective (6.22)

The linear terms in the auxiliary controls can be negative. Subtract their
values at fixed lower bounds before comparing individual contributions to
the available budget. The terminal coordinate needs either a compact range
or a positive quadratic weight. No cap on the slacks is assumed.
-/

public section

open Set

namespace SafeAutonomyCBF.PACBF.Objective

variable {n : ℕ} {U : Type*} [NormedAddCommGroup U]

/-- Only the nonnegative ray is sampled by the physical effort law. -/
theorem continuous_normalized [NormedSpace ℝ U] (D : Objective n)
    (hC : ContinuousOn D.C (Ici 0)) :
    Continuous (fun z : (U × (Fin n → ℝ)) × ℝ × (Fin n → ℝ) ↦
      D.normalized z.1.1 z.1.2 z.2.2 z.2.1) := by
  have he : Continuous (fun z : (U × (Fin n → ℝ)) × ℝ × (Fin n → ℝ) ↦ D.C ‖z.1.1‖) :=
    hC.comp_continuous continuous_fst.fst.norm (fun _ ↦ norm_nonneg _)
  unfold normalized
  exact (((continuous_const.mul (he.div_const _)).add (continuous_finsetSum _ fun i _ ↦
    continuous_const.mul (((continuous_apply i).comp continuous_fst.snd).div_const _))).add
      (continuous_finsetSum _ fun i _ ↦ continuous_const.mul
        ((((continuous_apply i).comp continuous_snd.snd).pow 2).div_const _))).add
    (continuous_const.mul (((continuous_snd.fst.sub continuous_const).pow 2).div_const _))

variable {D : Objective n}

private noncomputable def floorCost (D : Objective n) (L : Fin n → ℝ) : ℝ :=
  D.c₀ * (D.C 0 / D.effortScale) + ∑ i, D.W i * (L i / D.νScale i)

private theorem Valid.components_le (h : D.Valid) {u : U} {ν δ L : Fin n → ℝ} {r M : ℝ}
    (hl : ∀ i, L i ≤ ν i) (hm : D.normalized u ν δ r ≤ M) :
    (∀ i, D.W i * (ν i / D.νScale i) ≤
      M - D.floorCost L + D.W i * (L i / D.νScale i)) ∧
    (∀ i, D.P i * (δ i ^ 2 / D.δScale i ^ 2) ≤ M - D.floorCost L) ∧
    D.Q * ((r - D.target) ^ 2 / D.rScale ^ 2) ≤ M - D.floorCost L := by
  have hc : D.c₀ * (D.C 0 / D.effortScale) ≤ D.c₀ * (D.C ‖u‖ / D.effortScale) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (h.increasing.monotoneOn le_rfl (norm_nonneg _) (norm_nonneg _)) h.effort_pos.le) h.c_pos.le
  have ha (i : Fin n) : 0 ≤ D.W i * (ν i / D.νScale i) - D.W i * (L i / D.νScale i) :=
    sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (hl i) (h.ν_pos i).le) (h.W_pos i).le)
  have hb (i : Fin n) : 0 ≤ D.P i * (δ i ^ 2 / D.δScale i ^ 2) :=
    mul_nonneg (h.P_pos i).le (div_nonneg (sq_nonneg _) (sq_nonneg _))
  have hr : 0 ≤ D.Q * ((r - D.target) ^ 2 / D.rScale ^ 2) :=
    mul_nonneg h.Q_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))
  have hA := Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ ha i)
  have hB := Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ hb i)
  rw [Finset.sum_sub_distrib] at hA
  unfold normalized at hm
  unfold floorCost
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · have hi := Finset.single_le_sum (fun j _ ↦ ha j) (Finset.mem_univ i)
    rw [Finset.sum_sub_distrib] at hi
    linarith only [hc, hm, hi, hB, hr]
  · have hi := Finset.single_le_sum (fun j _ ↦ hb j) (Finset.mem_univ i)
    linarith only [hc, hm, hA, hi, hr]
  · linarith only [hc, hm, hA, hB]

private theorem unscale {w s x R : ℝ} (hw : 0 < w) (hs : 0 < s) (hx : w * (x / s) ≤ R) :
    x ≤ R / w * s :=
  (div_le_iff₀ hs).mp ((le_div_iff₀' hw).mpr hx)

private theorem unscale_sq {w s x R : ℝ} (hw : 0 < w) (hs : 0 < s)
    (hx : w * (x ^ 2 / s ^ 2) ≤ R) : |x| ≤ Real.sqrt (R / w * s ^ 2) := by
  simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt (unscale hw (sq_pos_of_pos hs) hx)

/-- An independent compact restriction on the terminal coordinate suffices
even at zero terminal weight. The lower bounds on ν can have either sign. -/
theorem Valid.isCompact_sublevel_of_mem [NormedSpace ℝ U] (h : D.Valid)
    {K : Set U} (hK : IsCompact K) (hC : ContinuousOn D.C (Ici 0))
    (L : Fin n → ℝ) (M : ℝ) {S : Set ℝ} (hS : IsCompact S) :
    IsCompact {z : (U × (Fin n → ℝ)) × ℝ × (Fin n → ℝ) |
      z.1.1 ∈ K ∧ (∀ i, L i ≤ z.1.2 i) ∧ z.2.1 ∈ S ∧
        D.normalized z.1.1 z.1.2 z.2.2 z.2.1 ≤ M} := by
  let R := M - D.floorCost L
  let A (i : Fin n) := (R + D.W i * (L i / D.νScale i)) / D.W i * D.νScale i
  let B (i : Fin n) := Real.sqrt (R / D.P i * D.δScale i ^ 2)
  apply ((hK.prod (isCompact_Icc (a := L) (b := A))).prod
    (hS.prod (isCompact_Icc (a := -B) (b := B)))).of_isClosed_subset
  · exact (hK.isClosed.preimage continuous_fst.fst).inter
      ((isClosed_Ici (a := L) |>.preimage continuous_fst.snd).inter
        ((hS.isClosed.preimage continuous_snd.fst).inter
          (isClosed_le (D.continuous_normalized hC) continuous_const)))
  · rintro z ⟨hu, hl, hr, hm⟩
    obtain ⟨ha, hb, _⟩ := h.components_le hl hm
    have hd (i : Fin n) := abs_le.mp (unscale_sq (h.P_pos i) (h.δ_pos i) (hb i))
    exact ⟨⟨hu, hl, fun i ↦ unscale (h.W_pos i) (h.ν_pos i) (ha i)⟩,
      hr, fun i ↦ (hd i).1, fun i ↦ (hd i).2⟩

/-- A strictly positive terminal weight supplies its own compact range.
No finite-dimensionality of the physical input space is required. -/
theorem Valid.isCompact_sublevel [NormedSpace ℝ U] (h : D.Valid) (hQ : 0 < D.Q)
    {K : Set U} (hK : IsCompact K) (hC : ContinuousOn D.C (Ici 0))
    (L : Fin n → ℝ) (M : ℝ) :
    IsCompact {z : (U × (Fin n → ℝ)) × ℝ × (Fin n → ℝ) |
      z.1.1 ∈ K ∧ (∀ i, L i ≤ z.1.2 i) ∧
        D.normalized z.1.1 z.1.2 z.2.2 z.2.1 ≤ M} := by
  let R := Real.sqrt ((M - D.floorCost L) / D.Q * D.rScale ^ 2)
  have hk := h.isCompact_sublevel_of_mem hK hC L M
    (isCompact_Icc (a := D.target - R) (b := D.target + R))
  convert hk using 1
  ext z
  refine ⟨fun ⟨hu, hl, hm⟩ ↦ ⟨hu, hl, ?_, hm⟩, fun ⟨hu, hl, _, hm⟩ ↦ ⟨hu, hl, hm⟩⟩
  have hr : |z.2.1 - D.target| ≤ R := unscale_sq hQ h.r_pos (h.components_le hl hm).2.2
  constructor <;> linarith only [(abs_le.mp hr).1, (abs_le.mp hr).2]

end SafeAutonomyCBF.PACBF.Objective
