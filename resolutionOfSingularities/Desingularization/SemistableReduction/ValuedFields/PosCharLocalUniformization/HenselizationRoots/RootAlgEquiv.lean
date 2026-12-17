import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselizationRoots.LocalUniformizationSetting
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.AlgebraicallyClosedValuedField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselizationRoot
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility

theorem isRoot_map_algEquiv (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) :
    henselizationEquiv p w C := by
  intro hp hS L F' hF'
  have : Fact p.Prime := ⟨hp⟩
  have : CharP Ω p := hS.1
  have : IsAlgClosed Ω := hS.2.1
  have : IsAlgClosed C := hS.2.2.2.1
  have : CharP C p := (RingHom.charP_iff_charP C.subtype p).2 inferInstance
  obtain ⟨E, hE, hiso, -⟩ := (Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.AlgebraicallyClosedValuedField.isHenselian_tfae p (Or.inr hS.2.2.2) L).1
  have hEF : E = F' := SetLike.coe_injective (hE.trans hF'.symm)
  subst hEF
  exact hiso

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselizationRoot
