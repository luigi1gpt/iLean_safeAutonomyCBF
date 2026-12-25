module

public import Examples.ACCTable
public import ILeanSafeAutonomyCBF.Dynamics.GlobalExistence
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Full-amplitude disturbance paths in the ACC comparison, §6.3.3

The disturbance pair can change from one hold to the next. On each hold
we use a continuous pair and require only the two specified amplitude bounds.
The force is chosen at the left endpoint and remains fixed for 0.1 s.
-/

open Set SafeAutonomyCBF
open Examples.ACCResistance (table Model)

namespace Examples.RACBFFull

@[expose] public noncomputable section

structure Noise where
  w : ℝ → ℝ
  e : ℝ → ℝ
  cw : Continuous w
  ce : Continuous e
  hw : ∀ t ∈ Icc (0 : ℝ) (1 / 10), w t ∈ Icc (-4) 4
  he : ∀ t ∈ Icc (0 : ℝ) (1 / 10), e t ∈ Icc (-(9 / 10)) (9 / 10)

def Sol (ω : Noise) (x : ℝ × ℝ) (u : ℝ) (f : ℝ → ℝ × ℝ) : Prop :=
  f 0 = x ∧ ∀ t ∈ Icc (0 : ℝ) (1 / 10),
    HasDerivWithinAt f (table.acceleration (f t).1 u + ω.e t, table.vp - (f t).1 + ω.w t)
      (Icc (0 : ℝ) (1 / 10)) t

def force (v : ℝ) : ℝ := if v ≤ 6 then 1650 else -32373 / 10

def Band (u v : ℝ) : Prop :=
  v ∈ Icc 3 20 ∧ (u = -32373 / 10 ∨ (u = 1650 ∧ v ≤ 31 / 5))

private theorem line (c m t : ℝ) :
    HasDerivAt (fun s ↦ c + m * s) m t := by
  simpa only [mul_one] using ((hasDerivAt_id' t).const_mul m).const_add c

private theorem fences {ω : Noise} {x : ℝ × ℝ} {u : ℝ} {f g : ℝ → ℝ × ℝ}
    (h₀ : f 0 = x) (hd : ∀ t ∈ Icc (0 : ℝ) (1 / 10),
      HasDerivWithinAt f (g t) (Icc (0 : ℝ) (1 / 10)) t)
    (hag : ∀ t ∈ Icc (0 : ℝ) (1 / 10), (f t).1 ∈ Icc (3 : ℝ) 20 →
      (g t).1 = table.acceleration (f t).1 u + ω.e t)
    {lo m hi n : ℝ} (hx : x.1 ∈ Icc lo hi)
    (hl : ∀ t ∈ Icc (0 : ℝ) (1 / 10), lo + m * t ∈ Icc (3 : ℝ) 20 ∧
      m < table.acceleration (lo + m * t) u + ω.e t)
    (hu : ∀ t ∈ Icc (0 : ℝ) (1 / 10), hi + n * t ∈ Icc (3 : ℝ) 20 ∧
      table.acceleration (hi + n * t) u + ω.e t < n)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 10)) :
    (f t).1 ∈ Icc (lo + m * t) (hi + n * t) := by
  let v := fun s ↦ (f s).1
  let a := fun s ↦ (g s).1
  have hv (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (1 / 10)) :
      HasDerivWithinAt v (a s) (Icc (0 : ℝ) (1 / 10)) s :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := f s)).comp_hasDerivWithinAt s (hd s hs)
  have hc : ContinuousOn v (Icc (0 : ℝ) (1 / 10)) := fun s hs ↦ (hv s hs).continuousWithinAt
  have hr (s : ℝ) (hs : s ∈ Ico (0 : ℝ) (1 / 10)) :
      HasDerivWithinAt v (a s) (Ici s) s :=
    (hv s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc hs.1 le_rfl))
  constructor
  · have hn : -v t ≤ -lo + -m * t := by
      refine image_le_of_deriv_right_lt_deriv_boundary hc.neg (fun s hs ↦ (hr s hs).neg)
        (by simpa [v, h₀] using hx.1) (line (-lo) (-m)) ?_ ht
      intro s hs he
      change -v s = _ at he
      have hs' := Ico_subset_Icc_self hs
      have hv' : (f s).1 = lo + m * s := by change v s = _; linarith
      apply neg_lt_neg
      change m < (g s).1
      rw [hag s hs' (hv'.symm ▸ (hl s hs').1), hv']
      exact (hl s hs').2
    change _ ≤ v t
    linarith
  · refine image_le_of_deriv_right_lt_deriv_boundary hc hr (by simpa [v, h₀] using hx.2)
      (line hi n) ?_ ht
    intro s hs he
    change (f s).1 = hi + n * s at he
    have hs' := Ico_subset_Icc_self hs
    change (g s).1 < n
    rw [hag s hs' (he.symm ▸ (hu s hs').1), he]
    exact (hu s hs').2

/-- During braking the speed stays between 6 − 4t and 20. During
acceleration it stays between 3 and 6 + 2t, even at full disturbance. -/
private theorem comparison {ω : Noise} {x : ℝ × ℝ} {f g : ℝ → ℝ × ℝ}
    (h₀ : f 0 = x) (hd : ∀ t ∈ Icc (0 : ℝ) (1 / 10),
      HasDerivWithinAt f (g t) (Icc (0 : ℝ) (1 / 10)) t)
    (hag : ∀ t ∈ Icc (0 : ℝ) (1 / 10), (f t).1 ∈ Icc (3 : ℝ) 20 →
      (g t).1 = table.acceleration (f t).1 (force x.1) + ω.e t)
    (hx : x.1 ∈ Icc (3 : ℝ) 20)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 10)) : Band (force x.1) (f t).1 := by
  unfold force at hag ⊢
  split_ifs at hag ⊢
  · next h =>
    have hv := fences (ω := ω) h₀ hd hag (m := 0) (n := 2) ⟨hx.1, h⟩
      (by
        intro s hs
        norm_num [mem_Icc, Model.acceleration, Model.resistance, Real.sign_of_pos, table]
        linarith only [(ω.he s hs).1])
      (by
        intro s hs
        have hb : (6 : ℝ) + 2 * s ∈ Icc 3 20 := by constructor <;> linarith [hs.1, hs.2]
        refine ⟨hb, ?_⟩
        have hr := table.resistance_pos (show 0 < 6 + 2 * s by linarith [hs.1])
        rw [Model.acceleration, show table.mass = 1650 from rfl]
        linarith only [hr, (ω.he s hs).2]) t ht
    refine ⟨⟨?_, ?_⟩, Or.inr ⟨rfl, ?_⟩⟩ <;> linarith only [hv.1, hv.2, ht.2]
  · next h =>
    have hv := fences (ω := ω) h₀ hd hag (m := -4) (n := 0) ⟨(not_le.mp h).le, hx.2⟩
      (by
        intro s hs
        have hb : (6 : ℝ) + -4 * s ∈ Icc 3 20 := by constructor <;> linarith [hs.1, hs.2]
        refine ⟨hb, ?_⟩
        have hp : 0 < 6 + -4 * s := by linarith [hb.1]
        rw [Model.acceleration, ← table.moving_eq hp]
        simp only [Model.movingResistance, table]
        linarith only [hb.2, pow_le_pow_left₀ hp.le hb.2 2, (ω.he s hs).1])
      (by
        intro s hs
        norm_num [mem_Icc, Model.acceleration, Model.resistance, Real.sign_of_pos, table]
        linarith only [(ω.he s hs).2]) t ht
    refine ⟨⟨?_, ?_⟩, Or.inl rfl⟩ <;> linarith only [hv.1, hv.2, ht.2]

theorem band_on {ω : Noise} {x : ℝ × ℝ} {f : ℝ → ℝ × ℝ}
    (hx : x.1 ∈ Icc (3 : ℝ) 20) (h : Sol ω x (force x.1) f)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 10)) : Band (force x.1) (f t).1 :=
  comparison (ω := ω) (g := fun s ↦
    (table.acceleration (f s).1 (force x.1) + ω.e s, table.vp - (f s).1 + ω.w s)) h.1 h.2
    (fun _ _ _ ↦ rfl) hx t ht

/-- A clipped Lipschitz field supplies a trajectory. The speed fences
then certify that it solves the physical equations on the whole hold. -/
theorem exists_sol (ω : Noise) (x : ℝ × ℝ) (hx : x.1 ∈ Icc (3 : ℝ) 20) :
    ∃ f, Sol ω x (force x.1) f := by
  let g (v : ℝ) := ((force x.1 - table.movingResistance v) / table.mass, table.vp - v)
  have hg : ContDiff ℝ 1 g := by
    unfold g Model.movingResistance
    simp only [div_eq_mul_inv]
    fun_prop
  have hl : (3 : ℝ) ≤ 20 := by norm_num
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc (a := (3 : ℝ)) (b := 20)) hg.locallyLipschitz.locallyLipschitzOn
  let F (z : ℝ × ℝ × ℝ) := g (projIcc 3 20 hl z.2.1) + (ω.e z.1, ω.w z.1)
  have hc : IsForwardCompleteFrom F 0 :=
    isForwardCompleteFrom_of_lipschitz
      (fun t _ ↦ (hK.to_restrict.comp ((LipschitzWith.projIcc hl).comp
        LipschitzWith.prod_fst)).add (LipschitzWith.const (ω.e t, ω.w t)))
      (fun z ↦ ((continuous_const (y := g (projIcc 3 20 hl z.1))).add
        (ω.ce.prodMk ω.cw)).continuousOn)
  obtain ⟨f, hf, h₀⟩ := hc x
  have hd : IsSolutionOn F f (Icc (0 : ℝ) (1 / 10)) :=
    IsSolutionOn.mono (T := Ici 0) hf Icc_subset_Ici_self
  have hag (t : ℝ) (ht : (f t).1 ∈ Icc (3 : ℝ) 20) :
      F (t, f t) = (table.acceleration (f t).1 (force x.1) + ω.e t,
        table.vp - (f t).1 + ω.w t) := by
    change g (projIcc 3 20 hl (f t).1) + _ = _
    rw [projIcc_of_mem hl ht]
    dsimp only [g, Model.acceleration]
    rw [table.moving_eq (by linarith [ht.1] : 0 < (f t).1)]
    rfl
  refine ⟨f, h₀, fun t ht ↦ ?_⟩
  have hb := comparison (ω := ω) (g := fun s ↦ F (s, f s)) h₀ hd
    (fun s _ h ↦ congrArg Prod.fst (hag s h)) hx t ht
  rw [← hag t hb.1]
  exact hd t ht

end
end Examples.RACBFFull
