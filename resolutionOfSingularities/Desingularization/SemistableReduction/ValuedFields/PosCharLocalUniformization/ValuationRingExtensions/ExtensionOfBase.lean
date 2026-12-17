import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationRingExtensions.SeparableResidueExtension
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.ResidueFromValueIndependence
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationCompatibility.RegularCompatibility
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

theorem extension_of_residueBase (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) :
    linkOfEdgeIntersection p w C :=
  compatibility_of_residueField_eq p w C (ResidueReduction.extension_of_residueBaseField p w C)

theorem extension_of_valuedBase (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) :
    linkOfEdge p w C :=
  compatibility_of_blowup p w C (Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.isResidueAlgIndependent_of_isValueIndependent p w C) (compatibility_of_isRegular p w C) (extension_of_residueBase p w C)

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility
