import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationRingExtensions.TamelyRamifiedExtension
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationRingExtensions.HenselianExtension
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationRingExtensions.FiniteOrderExtension
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

theorem transcendentalExtension_of_normal (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω)
    (hn : NormalizationCompatible p w C) : UniformizerCompatible p w C :=
  transcendentalExtension_of_generators p w C (extension_of_henselian p w C) (extension_of_finiteOrder p w C (extension_of_valueGroup p w C) hn)

theorem extension_of_notRamified (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω)
    (hn : NormalizationCompatible p w C) (hr : ResidueFieldCompatible p w C) : linkEulerCharacteristic p w C :=
  extension_of_tamelyRamified p w C (transcendentalExtension_of_normal p w C hn) hr

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility
