module

public import Examples.RobotDiskLearning
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Exact samples for the learned speed cap (§5.2.6)

The recurrence is independent of the QP proof. E counts only acceleration
effort and does not include the soft-row penalty.
-/

namespace Examples.RobotDisks.CapRun

@[expose] public noncomputable section

def step (k : ℝ) (z : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let b := k * z.2.1 - (1.5 - z.2.1 - k * (z.1 - 1))
  (z.1 + z.2.1 / 10 - b / 200, z.2.1 - b / 10, z.2.2 + b ^ 2 / 10)

def samples (k : ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (1, 1.5, 0)
  | i+1 => step k (samples k i)

def X (k : ℝ) (i : ℕ) : ℝ := (samples k i).1
def V (k : ℝ) (i : ℕ) : ℝ := (samples k i).2.1
def E (k : ℝ) (i : ℕ) : ℝ := (samples k i).2.2
def H (k : ℝ) (i : ℕ) : ℝ := score k (axis (X k i) (V k i))
def B (k : ℝ) (i : ℕ) : ℝ := k * V k i - H k i

theorem X_zero (k : ℝ) : X k 0 = 1 := rfl
theorem V_zero (k : ℝ) : V k 0 = 1.5 := rfl
theorem E_zero (k : ℝ) : E k 0 = 0 := rfl

theorem B_eq (k : ℝ) (i : ℕ) :
    B k i = k * V k i - (1.5 - V k i - k * (X k i - 1)) := rfl

theorem X_succ (k : ℝ) (i : ℕ) :
    X k (i+1) = X k i + V k i / 10 - B k i / 200 := by
  simp only [X, V, samples, step, B_eq]

theorem V_succ (k : ℝ) (i : ℕ) :
    V k (i+1) = V k i - B k i / 10 := by
  simp only [V, samples, step, B_eq, X]

theorem E_succ (k : ℝ) (i : ℕ) :
    E k (i+1) = E k i + B k i ^ 2 / 10 := by
  simp only [E, samples, step, B_eq, V, X]

theorem H_zero (k : ℝ) : H k 0 = 0 := by
  simp [H, score, axis, X_zero, V_zero]

theorem B_zero (k : ℝ) : B k 0 = k * 1.5 := by
  rw [B, H_zero, V_zero, sub_zero]

theorem H_succ (k : ℝ) (i : ℕ) :
    H k (i+1) = 0.9 * H k i + 0.005 * k * B k i := by
  simp only [H, score, axis, X_succ, V_succ, B_eq]
  ring

theorem B_succ (k : ℝ) (i : ℕ) :
    B k (i+1) = (1 - 0.105 * k) * B k i + 0.1 * H k i := by
  rw [B, V_succ, H_succ]
  unfold B
  ring

end
end Examples.RobotDisks.CapRun
