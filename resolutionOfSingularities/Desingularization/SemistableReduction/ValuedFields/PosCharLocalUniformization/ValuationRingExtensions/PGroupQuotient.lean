import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationRingExtensions.PGroupQuotientCriterion
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.GaloisPGroup
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

theorem isPGroup_quotient (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) (hp : p.Prime)
    (hS : LocalUniformizationSetting p w C) : WildInertiaTrivial p w C := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP Ω p := hS.1
  have : IsAlgClosed Ω := hS.2.1
  have : IsAlgClosed C := hS.2.2.2.1
  have : CharP C p := (RingHom.charP_iff_charP C.subtype p).2 inferInstance
  exact (isPGroup_quotient_iff p w C).2 (Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.isPGroup_galoisGroup (Or.inr hS.2.2.2))

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility
