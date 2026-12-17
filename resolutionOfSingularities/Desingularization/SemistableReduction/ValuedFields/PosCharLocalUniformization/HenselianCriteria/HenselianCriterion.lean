import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.AbhyankarCriteria
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselianCriteria.HenselianValuationRing
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselianCriteria.FiniteResidueField
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselianCriteria.IntegralResidueLift
universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ResidueLifting

theorem isHenselian_iff_exists_root_lift (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω NNReal) (C : Subfield Ω) :
    SemistableNormalForm.linkOfVertex p w C :=
  AbhyankarValuation.isValueIndependent_of_isOpen_subset p w C (residueField_finiteDimensional p w C) (exists_lift_residue p w C) (exists_unique_root_lift p w C)
    (valuationRing_isHenselian p w C) (isHenselian_trans p w C)

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ResidueLifting
