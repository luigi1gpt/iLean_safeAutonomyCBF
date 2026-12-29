module

import ILeanSafeAutonomyCBF
import IntegralDemo.HighExtrema
import all IntegralDemo.HighSequence
import all IntegralDemo.MultiAgent
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.NormNum

/-! # The two high-order certificates share one physical ego

The physical ego follows (t, 1), while both neighbours are stationary.
The first component of each certified state is the distance minus one.
Undo this translation before checking joint realizability.
-/

open Set Filter SafeAutonomyCBF SafeAutonomyCBF.ModelMatching
open SafeAutonomyCBF.EventDriven SafeAutonomyCBF.SampledData
open IntegralDemo.HighHold IntegralDemo.HighConvoy
open IntegralDemo.HighSequence (path τ T)

namespace IntegralDemo.SharedConvoy

noncomputable section

def peer (i : Bool) (_ : ℝ) : E := (position i, 0)
def delta (i : Bool) (t : ℝ) : E := relative i t + (1, 0)
def Q : E × E →L[ℝ] E := ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E
def project (_ : Bool) (z w : E) := Q (z, w) - (1, 0)

/-- The common ego and both parked vehicles satisfy the physical dynamics. -/
theorem physical :
    IsSolution (fun p ↦ field S p.2 0) path ∧
    ∀ i, IsSolution (fun p ↦ field S p.2 0) (peer i) := by
  constructor
  · intro t _
    change HasDerivWithinAt path (field S (path t) 0) (Ici 0) t
    rw [show field S (path t) 0 = (1, 0) by simp [path, field, S]]
    exact ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (1 : ℝ))).hasDerivWithinAt
  · intro i t _
    change HasDerivWithinAt (peer i) (field S (peer i t) 0) (Ici 0) t
    rw [show field S (peer i t) 0 = 0 by simp [peer, field, S]]
    exact (hasDerivAt_const t (peer i t)).hasDerivWithinAt

theorem projection (i : Bool) (t : ℝ) :
    relative i t = project i (path t) (peer i t) := by
  simp [relative, project, Q, path, peer]

theorem project_diff (i : Bool) (z : E × E) :
    HasFDerivAt (fun w : E × E ↦ project i w.1 w.2) Q z :=
  Q.hasFDerivAt.sub_const (1, 0)

/-- For any command, the linear part of the projection sends the physical
pair velocity to the certified double-integrator field. -/
theorem transport (i : Bool) (z w : E) (u : ℝ) :
    Q (field S z u, field S w 0) = field S (project i z w) u := by
  ext <;> simp [Q, field, S, project]

/-- Varying the ego input from zero to one leaves the peer velocity unchanged. -/
theorem physical_direction (z w : E) :
    (field S z 1, field S w 0) - (field S z 0, field S w 0) = ((0, 1), 0) := by
  ext <;> simp [field, S]

theorem col_margin (n : ℕ) :
    ColumnDwell (coeff n) (τ.tick n) (τ.tick (n + 1)) (1 / 4) 1 := by
  rw [coeff_one]
  refine ⟨fun _ ↦ continuousOn_const, fun _ ↦ by norm_num, ?_⟩
  intro i t ht
  simpa using ht.1

theorem diverges :
    Tendsto (fun n ↦ ∑ _k ∈ Finset.range n, (1 : ℝ) / 4 / 1) atTop atTop := by
  simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
    (show (0 : ℝ) < 1 / 4 by norm_num)

/-- Add back the one-unit safety displacement before reconstructing the ego. -/
theorem relative_data : IsRelativeOn delta peer path (Ici 0) := by
  intro i t _
  simp [delta, relative, path, peer]

theorem compatible : ConsistentOn delta peer (Ici 0) :=
  (exists_relative_iff delta peer (Ici 0)).mp ⟨path, relative_data⟩

theorem both_components :
    ConsistentOn (fun i t ↦ (delta i t).1) (fun i t ↦ (peer i t).1) (Ici 0) ∧
    ConsistentOn (fun i t ↦ (delta i t).2) (fun i t ↦ (peer i t).2) (Ici 0) :=
  (exists_relative_prod_iff delta peer (Ici 0)).mp ⟨path, relative_data⟩

/-- The consistency criterion recovers the same state on the full time ray,
including the velocity component. -/
theorem reconstruction :
    ∃ z, IsRelativeOn delta peer z (Ici 0) ∧ IsSolution (fun p ↦ field S p.2 0) z ∧
      EqOn z path (Ici 0) := by
  have eq : (fun t ↦ delta false t + peer false t) = path := by
    funext t
    simp [delta, relative, path, peer]
  obtain ⟨z, hz, run⟩ := (exists_relative_solution_iff delta peer (Ici 0)
    (fun p ↦ field S p.2 0) false).mpr ⟨compatible, by rw [eq]; exact physical.1⟩
  exact ⟨z, hz, run, hz.unique relative_data⟩

/-- Physical ego input direction for the translated relative projection.
The zero component of the neighbouring vehicle is an input derivative,
independently of the actual acceleration chosen by this controller. -/
theorem ego_column (n : ℕ) (i : Bool) (z : J) (d : E) :
    (model n i).col () (z, d) = (model n i).projectedCol Q z (0, 1) 0 := by
  apply (model n i).col_eq_ego_of_peer_zero Q (y := (0 : E)) _ rfl d
  simp [Q, model, P, S]

def physicalSignal (n : ℕ) (i : Bool) (t : ℝ) :=
  (model n i).projectedCol Q (jetAt 2 (relative i) (relative i) (T n) t) (0, 1) 0

theorem signal_eq (n : ℕ) : physicalSignal n = coeff n := by
  funext i t
  exact (ego_column n i _ _).symm

/-- The common command and both projected certificates give coverage and
all-time pair safety with the physical ego input columns as event signals. -/
theorem shared_execution :
    τ.Covers (Ici (τ.tick 0)) ∧
    ∀ t ∈ Ici (τ.tick 0), ∀ i, 0 ≤ (project i (path t) (peer i t)).1 := by
  refine seven_high (τ := τ) (x := relative) (F := fun _ ↦ field S)
    (g := fun _ ↦ Prod.fst) (m := fun _ ↦ 2) (α := fun _ ↦ P.α)
    (u := fun _ ↦ 0) (margin := fun _ ↦ 1 / 4) (speed := fun _ ↦ 1)
    (cols := physicalSignal) (z := path) (y := peer) (project := project)
    (fun _ ↦ by decide) piece
    (fun _ _ ↦ by change command P.dir (fun _ ↦ 0) = 0; simp [command])
    (fun i t _ ↦ projection i t) margin ?_ (fun _ ↦ by norm_num)
    (fun _ ↦ zero_lt_one) ?_ diverges start link
  · intro n
    rw [signal_eq]
    exact col_margin n
  · intro n
    rw [signal_eq]
    exact first_global n

theorem physical_gaps : ∀ t ∈ Ici (0 : ℝ), ∀ i, 1 ≤ (path t).1 - (peer i t).1 := by
  have h := shared_execution.2
  rw [show τ.tick 0 = 0 by simp [τ, Schedule.periodic]] at h
  exact fun t ht i ↦ sub_nonneg.mp (h t ht i)

/-- Reconstruct the physical ego from a single neighbour and check the
equations of motion on the domains used by the certificates. -/
theorem reconstructed_hold (n : ℕ) :
    IsSolutionOn (fun p ↦ field S p.2 0) (fun t ↦ delta false t + peer false t) (T n) := by
  have h := ((exists_relative_solution_iff delta peer (Ici 0)
    (fun p ↦ field S p.2 0) false).mp ⟨path, relative_data, physical.1⟩).2
  apply h.mono
  intro t ht
  have hz : τ.tick 0 = 0 := by simp [τ, Schedule.periodic]
  exact hz.ge.trans ((τ.strict.monotone (Nat.zero_le n)).trans ht.1)

/-- The converse construction uses consistent data and the equation of
motion of one reconstruction, without passing the ego as a witness. -/
theorem certified_ego :
    ∃ z, IsRelativeOn delta peer z (Ici 0) ∧
      (∀ n, IsSolutionOn (fun p ↦ field S p.2 0) z (T n)) ∧
      τ.Covers (Ici 0) ∧ ∀ t ∈ Ici (0 : ℝ), ∀ i, 1 ≤ (z t).1 - (peer i t).1 := by
  have h := relative_high_iff (τ := τ) (x := relative) (F := fun _ ↦ field S)
    (g := fun _ ↦ Prod.fst) (m := fun _ ↦ 2) (α := fun _ ↦ P.α)
    (u := fun _ ↦ 0) (margin := fun _ ↦ 1 / 4) (speed := fun _ ↦ 1) (cols := coeff)
    (fun _ ↦ by decide) piece
    (fun _ _ ↦ by change command P.dir (fun _ ↦ 0) = 0; simp [command])
    margin col_margin (fun _ ↦ by norm_num) (fun _ ↦ zero_lt_one)
    first_global diverges start link peer (fun _ ↦ (1, 0)) (fun p ↦ field S p.2) false
  rw [show τ.tick 0 = 0 by simp [τ, Schedule.periodic]] at h
  obtain ⟨z, hz, run, covered, safe⟩ := h.mpr ⟨compatible, reconstructed_hold⟩
  exact ⟨z, hz, run, covered, fun t ht i ↦ sub_nonneg.mp (safe t ht i)⟩

end

end IntegralDemo.SharedConvoy
