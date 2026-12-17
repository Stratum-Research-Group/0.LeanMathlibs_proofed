import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationRingExtensions.CyclicExtension
import Desingularization.SemistableReduction.ValuedFields.LocalUniformizationComposition.LocalUniformizationProperties
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility

theorem isPGroup_quotient_iff (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) :
    WildInertiaTrivial p w C ↔ Desingularization.SemistableReduction.RegularModels.LocalUniformization.IsPGroupExtension C Ω w p := Iff.rfl

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility
