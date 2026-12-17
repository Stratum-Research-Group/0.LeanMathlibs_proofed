import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ShiftedPolynomialBaseChange
import Mathlib
open scoped TensorProduct

namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe w

noncomputable section

variable {n : ℕ} {S : Type w} [CommRing S]

theorem algebraMap_iteratedPolynomial_eq_toShifted (C : LogChart n S) (γ : Fin n → ℕ) (f : IteratedPolynomial n) :
    algebraMap (IteratedPolynomial n) (ShiftedPolynomialBaseChange C γ) f = toShifted C γ (f ⊗ₜ[IntPolynomial n] (1 : ChartRing C)) := rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm
