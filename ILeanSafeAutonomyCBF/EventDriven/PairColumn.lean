module

public import ILeanSafeAutonomyCBF.EventDriven.HighJet

set_option linter.style.header false

/-!
# Physical input directions in a high-order pair certificate

Use the differential of the state projection on the *model* direction.
Translations in a relative position do not affect this linear map.
The last-level differential acts at the given jet with the error slots held
fixed. Its interpretation as a derivative requires the usual smoothness.
-/

@[expose] public noncomputable section

namespace SafeAutonomyCBF.EventDriven.HighData

variable {E X Y U ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {m : ℕ} {i : κ}

variable (P : HighData E U ι κ m) (Q : X × Y →L[ℝ] E)

/-- Contribution of an ego direction and a peer direction after projection. -/
def projectedCol (z : Jet E m) (x : X) (y : Y) : ℝ := P.grad z (Q (x, y), 0)

variable {z : Jet E m} {x : X} {y : Y}

/-- The contribution omitted by using the ego direction alone. -/
theorem col_sub_ego (hg : P.A.g z.1 (P.dir i) = Q (x, y)) (d : E) :
    P.col i (z, d) - P.projectedCol Q z x 0 = P.projectedCol Q z 0 y := by
  change P.grad z (P.A.g z.1 (P.dir i), 0) - P.grad z (Q (x, 0), 0) =
    P.grad z (Q (0, y), 0)
  rw [hg, ← map_sub]
  congr 1
  ext <;> simp [← map_sub]

/-- A nonzero peer direction is harmless exactly when its projected
contribution is annihilated by the last-level differential. -/
theorem col_eq_ego_iff (hg : P.A.g z.1 (P.dir i) = Q (x, y)) (d : E) :
    P.col i (z, d) = P.projectedCol Q z x 0 ↔ P.projectedCol Q z 0 y = 0 := by
  rw [← P.col_sub_ego Q hg d, sub_eq_zero]

/-- An uncontrolled peer component is sufficient for identification. -/
theorem col_eq_ego_of_peer_zero (hg : P.A.g z.1 (P.dir i) = Q (x, y))
    (hy : y = 0) (d : E) : P.col i (z, d) = P.projectedCol Q z x 0 := by
  subst y
  change P.grad z (P.A.g z.1 (P.dir i), 0) = P.grad z (Q (x, 0), 0)
  rw [hg]

/-- Direct pair coordinates require no additional projection hypothesis. -/
theorem pair_col_eq_ego_iff (R : HighData (X × Y) U ι κ m) (j : κ)
    (w : Jet (X × Y) m) (d : X × Y) :
    R.col j (w, d) = R.grad w (((R.A.g w.1 (R.dir j)).1, 0), 0) ↔
      R.grad w ((0, (R.A.g w.1 (R.dir j)).2), 0) = 0 :=
  R.col_eq_ego_iff (ContinuousLinearMap.id ℝ (X × Y)) (i := j) (z := w)
    (x := (R.A.g w.1 (R.dir j)).1) (y := (R.A.g w.1 (R.dir j)).2) rfl d

/-- Relative coordinates subtract the peer contribution, even when the
model is expressed in a translated gap coordinate. -/
theorem relative_col {v w : E} (hg : P.A.g z.1 (P.dir i) = v - w) (d : E) :
    P.col i (z, d) = P.grad z (v, 0) - P.grad z (w, 0) := by
  change P.grad z (P.A.g z.1 (P.dir i), 0) = _
  rw [hg, ← map_sub]
  simp

end SafeAutonomyCBF.EventDriven.HighData
