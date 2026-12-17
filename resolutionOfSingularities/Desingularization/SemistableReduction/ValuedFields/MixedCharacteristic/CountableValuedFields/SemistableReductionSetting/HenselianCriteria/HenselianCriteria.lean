import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.ValueIndependence
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.Henselization
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.HenselLemma
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.HenselizationUniqueness
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselianCriteria.HenselianValuationRing
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationCompatibility.SemistableNormalForm
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.HenselianField
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CountableValuedFields.SemistableReductionSetting.SemistableReductionSetting
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CountableValuedFields.Henselization.HenselizationValuationIso
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.LocalReduction.HenselCriterion
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ResidueLifting
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm hiding linkOfVertex
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation hiding AbhyankarType algebraicHenselization HenselianField HenselianTransfer henselRoot isValueIndependent_of_isResidueAlgIndependent

variable (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω)

lemma isHenselian_of_subsingleton (hS : SemistableReductionSetting p w C) : Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.trivialValuation C Ω w := Or.inr hS.2.2.2

lemma isHenselian_of_hensel_condition (hS : SemistableReductionSetting p w C) : Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselizationUniversalProperty C Ω w := by
  haveI : IsAlgClosed C := hS.2.2.2.1
  haveI : IsAlgClosed Ω := hS.2.1
  exact Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.henselization_isHenselian (isHenselian_of_subsingleton p w C hS)

lemma exists_lift_of_isHenselian (hp : p.Prime) (hS : SemistableReductionSetting p w C) : Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselLemma C Ω w := by
  haveI : IsAlgClosed C := hS.2.2.2.1
  haveI : IsAlgClosed Ω := hS.2.1
  have : Fact p.Prime := ⟨hp⟩
  haveI : CharZero Ω := hS.1.1
  haveI : CharZero C := ((algebraMap C Ω).charZero_iff (algebraMap C Ω).injective).2 inferInstance
  have hw := isHenselian_of_subsingleton p w C hS
  have hB := Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.henselization_isHenselian hw
  exact Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.hensel_lemma hw hB (Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.newtonPolygon_slopes_eq_valuation_roots hw) (Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.Valuations.valuation_isIso (p := p) hw hB)

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.LocalReduction.HenselCriterion
