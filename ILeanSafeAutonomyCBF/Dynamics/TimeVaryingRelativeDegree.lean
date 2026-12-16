module

public import ILeanSafeAutonomyCBF.Dynamics.RelativeDegree
import Mathlib.Analysis.Calculus.FDeriv.Prod

set_option linter.style.header false

/-!
# Relative degree for time-dependent outputs of a control-affine system

The drift operator on space-time differentiates in the direction (1, f).
Its iterates include the mixed derivatives omitted by simply adding the
pure time and state derivatives. The input row acts on the state only.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.ControlAffineSystem

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- The drift of (2.11) as a field on time-state pairs. -/
def timeDrift (S : ControlAffineSystem E U) (p : ℝ × E) : E := S.f p.2

/-- Spatial Lie derivative with the time coordinate held fixed. -/
def timeLieF (S : ControlAffineSystem E U) (b : ℝ × E → ℝ) (p : ℝ × E) : ℝ :=
  S.lieF (fun z ↦ b (p.1, z)) p.2

/-- The input coefficient with time held fixed. -/
def timeLieG (S : ControlAffineSystem E U) (b : ℝ × E → ℝ) (p : ℝ × E) : U →L[ℝ] ℝ :=
  S.lieG (fun z ↦ b (p.1, z)) p.2

/-- Iterate the full drift derivative, starting from the output itself. -/
def iteratedTotalF (S : ControlAffineSystem E U) (b : ℝ × E → ℝ) : ℕ → ℝ × E → ℝ
  | 0 => b
  | i + 1 => totalDerivative S.timeDrift (iteratedTotalF S b i)

/-- Uniform structural relative degree on a nonempty space-time region. -/
structure HasTimeRelativeDegreeOn (S : ControlAffineSystem E U) (b : ℝ × E → ℝ)
    (D : Set (ℝ × E)) (m : ℕ) : Prop where
  nonempty : D.Nonempty
  pos : 0 < m
  smooth : ∀ i < m, ∀ p ∈ D, DifferentiableAt ℝ (S.iteratedTotalF b i) p
  lower : ∀ i, i + 1 < m → ∀ p ∈ D, S.timeLieG (S.iteratedTotalF b i) p = 0
  leading : ∀ p ∈ D, S.timeLieG (S.iteratedTotalF b (m - 1)) p ≠ 0

variable {S : ControlAffineSystem E U} {b : ℝ × E → ℝ} {D D' : Set (ℝ × E)} {m n i : ℕ}

/-- The total derivative splits into the full drift rate and the actual input term. -/
theorem totalDerivative_closedLoop (k : ℝ × E → U) {p : ℝ × E}
    (hb : DifferentiableAt ℝ b p) :
    totalDerivative (S.closedLoop k) b p =
      totalDerivative S.timeDrift b p + S.timeLieG b p (k p) := by
  rw [totalDerivative_eq _ hb, totalDerivative_eq _ hb, closedLoop, map_add, ← add_assoc]
  rfl

/-- Zeroth total drift iterate. -/
@[simp] theorem iteratedTotalF_zero : S.iteratedTotalF b 0 = b := rfl

/-- One step of the total drift recursion. -/
theorem iteratedTotalF_succ : S.iteratedTotalF b (i + 1) =
    totalDerivative S.timeDrift (S.iteratedTotalF b i) := rfl

private theorem differentiableAt_snd_iff {c : E → ℝ} {p : ℝ × E} :
    DifferentiableAt ℝ (c ∘ Prod.snd) p ↔ DifferentiableAt ℝ c p.2 := by
  constructor
  · intro hd
    have hm := (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2).differentiableAt
    exact hd.comp (f := fun z : E ↦ (p.1, z)) (g := c ∘ Prod.snd) p.2 hm
  · exact fun hd ↦ hd.comp p differentiableAt_snd

/-- For an autonomous output every total drift iterate agrees with its spatial
counterpart. This is an operator identity, including the default derivative
at singular points. Certificates separately require differentiability. -/
theorem iteratedTotalF_autonomous {c : E → ℝ} :
    S.iteratedTotalF (c ∘ Prod.snd) i = S.iteratedLieF c i ∘ Prod.snd := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iteratedTotalF_succ, ih, iteratedLieF_succ]
    funext p
    by_cases hd : DifferentiableAt ℝ (S.iteratedLieF c i) p.2
    · rw [totalDerivative, (hd.hasFDerivAt.comp p hasFDerivAt_snd).fderiv]
      rfl
    · have hn : ¬ DifferentiableAt ℝ (S.iteratedLieF c i ∘ Prod.snd) p :=
        fun h ↦ hd (differentiableAt_snd_iff.mp h)
      rw [totalDerivative, fderiv_zero_of_not_differentiableAt hn, Function.comp_apply,
        lieF, fderiv_zero_of_not_differentiableAt hd, zero_apply, zero_apply]

/-- The time-dependent definition specializes to Definition 3.1 on the state
projection of the region. The region need not be a Cartesian product. -/
theorem hasTimeRelativeDegreeOn_autonomous_iff {c : E → ℝ} :
    S.HasTimeRelativeDegreeOn (c ∘ Prod.snd) D m ↔ S.HasRelativeDegreeOn c (Prod.snd '' D) m := by
  constructor
  · intro h
    refine ⟨h.nonempty.image _, h.pos, ?_, ?_, ?_⟩
    · rintro i hi _ ⟨p, hp, rfl⟩
      have hd := h.smooth i hi p hp
      rw [iteratedTotalF_autonomous] at hd
      exact differentiableAt_snd_iff.mp hd
    · rintro i hi _ ⟨p, hp, rfl⟩
      have he := h.lower i hi p hp
      rw [iteratedTotalF_autonomous] at he
      exact he
    · rintro _ ⟨p, hp, rfl⟩
      have he := h.leading p hp
      rw [iteratedTotalF_autonomous] at he
      exact he
  · intro h
    refine ⟨?_, h.pos, ?_, ?_, ?_⟩
    · obtain ⟨_, p, hp, _⟩ := h.nonempty
      exact ⟨p, hp⟩
    · intro i hi p hp
      rw [iteratedTotalF_autonomous, differentiableAt_snd_iff]
      exact h.smooth i hi _ (mem_image_of_mem _ hp)
    · intro i hi p hp
      rw [iteratedTotalF_autonomous]
      exact h.lower i hi _ (mem_image_of_mem _ hp)
    · intro p hp
      rw [iteratedTotalF_autonomous]
      exact h.leading _ (mem_image_of_mem _ hp)

namespace HasTimeRelativeDegreeOn

/-- Restrict a certificate to any nonempty space-time subregion. -/
theorem mono (h : S.HasTimeRelativeDegreeOn b D m) (hsub : D' ⊆ D) (hne : D'.Nonempty) :
    S.HasTimeRelativeDegreeOn b D' m :=
  ⟨hne, h.pos, fun i hi p hp ↦ h.smooth i hi p (hsub hp),
    fun i hi p hp ↦ h.lower i hi p (hsub hp), fun p hp ↦ h.leading p (hsub hp)⟩

/-- A common space-time point forces uniform degrees to agree. -/
theorem unique_of_mem (h : S.HasTimeRelativeDegreeOn b D m)
    (h' : S.HasTimeRelativeDegreeOn b D' n) {p : ℝ × E} (hp : p ∈ D) (hp' : p ∈ D') : m = n := by
  have hm := h.pos
  have hn := h'.pos
  rcases lt_trichotomy m n with hlt | he | hgt
  · exact False.elim (h.leading p hp (h'.lower (m - 1) (by omega) p hp'))
  · exact he
  · exact False.elim (h'.leading p hp' (h.lower (n - 1) (by omega) p hp))

variable {k : ℝ × E → U} {x : ℝ → E} {T : Set ℝ} {t : ℝ}

/-- All actual output derivatives below the relative degree agree with the
drift recursion along a solution segment whose space-time graph lies in D. -/
theorem iteratedDerivWithin_eq (h : S.HasTimeRelativeDegreeOn b D m)
    (hx : IsSolutionOn (S.closedLoop k) x T) (hD : ∀ s ∈ T, (s, x s) ∈ D)
    (hT : UniqueDiffOn ℝ T) (hi : i < m) :
    EqOn (iteratedDerivWithin i (fun s ↦ b (s, x s)) T)
      (fun s ↦ S.iteratedTotalF b i (s, x s)) T := by
  induction i with
  | zero =>
    rw [iteratedDerivWithin_zero, iteratedTotalF_zero]
    exact fun _ _ ↦ rfl
  | succ i ih =>
    have he := ih (by omega)
    intro s hs
    rw [iteratedDerivWithin_succ, derivWithin_congr he (he hs)]
    have hb := h.smooth i (by omega) _ (hD s hs)
    have hd := hx.hasDerivWithinAt_totalDerivative hs hb
    rw [totalDerivative_closedLoop k hb, h.lower i hi _ (hD s hs), zero_apply, add_zero] at hd
    exact hd.derivWithin (hT s hs)

/-- The derivative at the relative degree has an explicit input term, using
the full drift iterates of the output and the actual control on the trajectory. -/
theorem iteratedDerivWithin_leading (h : S.HasTimeRelativeDegreeOn b D m)
    (hx : IsSolutionOn (S.closedLoop k) x T) (hD : ∀ s ∈ T, (s, x s) ∈ D)
    (hT : UniqueDiffOn ℝ T) (ht : t ∈ T) :
    iteratedDerivWithin m (fun s ↦ b (s, x s)) T t =
      S.iteratedTotalF b m (t, x t) +
      S.timeLieG (S.iteratedTotalF b (m - 1)) (t, x t) (k (t, x t)) := by
  have hm := h.pos
  have hi : m - 1 < m := by omega
  have he := h.iteratedDerivWithin_eq hx hD hT hi
  have hb := h.smooth _ hi _ (hD t ht)
  have hd := hx.hasDerivWithinAt_totalDerivative ht hb
  rw [totalDerivative_closedLoop k hb, ← iteratedTotalF_succ, Nat.sub_add_cancel hm] at hd
  have hlast := (hd.congr he (he ht)).derivWithin (hT t ht)
  rwa [← iteratedDerivWithin_succ, Nat.sub_add_cancel hm] at hlast

end HasTimeRelativeDegreeOn

end SafeAutonomyCBF.ControlAffineSystem
