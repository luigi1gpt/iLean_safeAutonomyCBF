module

public import Examples.RACBFOptimalRun

/-! # The initial RACBF program at full noise in §6.3.3

The gain is the corrected value 0.12. The other parameters, cost and
constraints are unchanged from the existing robust ACC example.
-/

open Examples.RACBFOptimalRun Examples.RACBFACC
open Examples.PACBFACC (noisyRoad)
open Examples.PACBFForce (start)

namespace Examples.RACBFHold

@[expose] public noncomputable section

def k : ℝ := 3 / 25
def init : State := (start, 3, 0)
def Q := program k noisyRoad 0 init
def uStar : ℝ := -241218 / 100
def nuStar : ℝ := -1 / 5
def aStar : ℝ := -15832 / 10000
def zStar : Cmd := ((uStar, nuStar), 0, fun _ ↦ 160 - 8 * aStar)

end

end Examples.RACBFHold
