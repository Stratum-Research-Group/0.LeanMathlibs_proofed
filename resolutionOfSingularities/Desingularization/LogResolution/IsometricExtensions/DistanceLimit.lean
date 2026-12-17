import Desingularization.LogResolution.IsometricExtensions.MatrixDistanceLimit

namespace Desingularization.LogResolution.FiberSystems.UltralimitOfGraphPoints

variable {j : ℕ}

lemma norm_apply_le_of_norm_le {E : Type*} [NormedField E] {e : Fin j → E} {ρ : ℝ} (h : ‖e‖ ≤ ρ) (m : Fin j) :
    ‖e m‖ ≤ ρ :=
  le_trans (norm_le_pi_norm e m) h

end Desingularization.LogResolution.FiberSystems.UltralimitOfGraphPoints
