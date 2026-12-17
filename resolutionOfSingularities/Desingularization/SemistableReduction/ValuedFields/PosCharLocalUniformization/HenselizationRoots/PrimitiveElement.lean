import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselizationRoots.RootConstruction
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselizationRoot
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility

def thetaElement {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) {s : ℕ} (W : Fin s → Ω)
    (θ : Ω) : Prop :=
  w θ ≤ 1 ∧ ∃ P : Polynomial (MvPolynomial (Fin s) C),
    (∀ n d, w (((P.coeff n).coeff d : C) : Ω) ≤ 1) ∧ w (evalWeight C W P.leadingCoeff) = 1 ∧
    (P.map (evalWeight C W)).eval θ = 0 ∧ w ((P.map (evalWeight C W)).derivative.eval θ) = 1

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselizationRoot
