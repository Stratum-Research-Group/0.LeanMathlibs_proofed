import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationRingExtensions.RamifiedExtension
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselizationRoots.RootExistence
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

theorem extension_of_ramifiedLift (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω)
    (hl : Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselizationPrimitiveElement.liftToHenselization p w C) : linkEulerCharacteristic p w C :=
  extension_of_ramified p w C (Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselizationRoot.exists_root p w C hl (exists_unramified_lift p w C))

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility
