module

public import Mathlib.Analysis.Calculus.FDeriv.Bilinear

set_option linter.style.header false

/-! # Local Lipschitz regularity of the closed loop in Equation (2.11) -/

public section

namespace SafeAutonomyCBF

/-- Substituting a locally Lipschitz feedback law into (2.11) yields a locally
Lipschitz vector field in time and state. Evaluation of a continuous linear map
is bounded bilinear, hence locally Lipschitz. -/
theorem locallyLipschitz_closedLoop {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : E → E} {g : E → U →L[ℝ] E} {k : ℝ × E → U}
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) (hk : LocallyLipschitz k) :
    LocallyLipschitz (fun p : ℝ × E ↦ f p.2 + g p.2 (k p)) := by
  have hsnd : LocallyLipschitz (@Prod.snd ℝ E) := LipschitzWith.prod_snd.locallyLipschitz
  have heval : LocallyLipschitz (fun p : (U →L[ℝ] E) × U ↦ p.1 p.2) :=
    fun p ↦ (isBoundedBilinearMap_apply.hasStrictFDerivAt p).exists_lipschitzOnWith
  exact (hf.comp hsnd).add (heval.comp ((hg.comp hsnd).prodMk hk))

end SafeAutonomyCBF
