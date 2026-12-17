import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.ValueIndependence
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.AbhyankarValuation
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.TorsionValueGroup
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.GaussValuationFractionField
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.FiniteOver
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.MvPolynomialGaussValuation
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.ResidueFromValueIndependence
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.SeparableResidueGenerator
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.PerfectResidueField
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.ResidueLift
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.ResidueFieldFiniteType
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationCompatibility.ResidueFieldCompatibility
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationCompatibility.RegularCompatibility
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation

theorem isTorsion_quotient_valueGroup (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) :
    torsionPart p w C :=
  isTorsion_quotient_valueGroup_of_isAlgebraic p w C (gaussValuation_eq p w C) (finite_over_base p w C)

theorem isAbhyankar_of_isResidueAlgIndependent (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω)
    (hR : residualPart p w C) : AbhyankarType p w C :=
  isAbhyankar_of_isValueIndependent p w C (isTorsion_quotient_valueGroup p w C) (exists_basis_isValueIndependent p w C) hR

theorem isValueIndependent_of_restrict (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω)
    (hR : residualPart p w C) (h2 : henselRoot p w C) (h3 : HenselianField p w C) (h4 : HenselianTransfer p w C) :
    SemistableNormalForm.linkOfVertex p w C :=
  isValueIndependent_of_isResidueAlgIndependent p w C (isAbhyankar_of_isResidueAlgIndependent p w C hR) h2 h3 h4 (isHenselian_of_isAlgebraic p w C)

theorem isValueIndependent_of_isOpen (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω)
    (hK : ResidueFieldFiniteType p w C) (hL : liftResidue p w C) (h2 : henselRoot p w C) (h3 : HenselianField p w C)
    (h4 : HenselianTransfer p w C) : SemistableNormalForm.linkOfVertex p w C :=
  isValueIndependent_of_restrict p w C (residue_eq_of p w C hK exists_isSeparable_generator hL) h2 h3 h4

theorem isValueIndependent_of_isOpen_subset (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω)
    (hK : ResidueFieldFinite p w C) (hL : liftResidue p w C) (h2 : henselRoot p w C) (h3 : HenselianField p w C)
    (h4 : HenselianTransfer p w C) : SemistableNormalForm.linkOfVertex p w C :=
  isValueIndependent_of_isOpen p w C (finiteType_residueField p w C hK) hL h2 h3 h4

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation
