import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ToricVerticalPoints.MonomialFaceCutting
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ToricVerticalPoints.StrataFiniteDiscrete
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdeals.LocalToricity
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.LevelProperties
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata

theorem verticalLocalToricProperties_of_isDiscretelyValued {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hD : IsDiscretelyValued vk) (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk)
    (hI : IdealSheafProperties vk) (hK : KrullDomainProperty vk) (hGC : LogCharts.LogChartNearGoodPoint vk) (hCG : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart.LogChartGoodAtVerticalPoints vk) (hMonomialEqUnitMulTerm : LogCharts.MonomialEqUnitMulTerm vk)
    (hTermMemMonomialsNonUnit : LogCharts.TermMemMonomialsAndNonUnitIff vk) (hFP : FaceRadicalPrime vk) : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata.PullbackMonomialsLocallyToric vk where
  ordF := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.ord_mul_div_nonneg_and_ord_unit_mul vk
  fin := Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata.finite_componentsThrough hB hI hV hK
  div := Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata.div_mem_iff_forall_ord_le hB hD hI hV hK
  gen := Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata.exists_monomial_cutting_face_of_le hB hI hV hK hGC hCG hMonomialEqUnitMulTerm hTermMemMonomialsNonUnit hFP
  face := Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata.exists_le_stratum_le_component_iff_ord_eq_zero vk hB hV hI hGC hCG hMonomialEqUnitMulTerm hTermMemMonomialsNonUnit (LogCharts.faceEqUnitFaceOfGeneralization_of_discretelyValuedBaseSubfield vk) hFP
  uniq := Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata.stratum_eq_of_componentsThrough_eq vk hB hV hI hGC hCG hMonomialEqUnitMulTerm hTermMemMonomialsNonUnit (LogCharts.noFreeCoordOfRadicalMonomials_of_monomialEqUnitMulTerm vk hB hGC hMonomialEqUnitMulTerm) hK hFP hD
  strata := Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata.strata_finite_of_isDiscretelyValued vk hB hV hI hGC hCG hMonomialEqUnitMulTerm hD

end Desingularization.SemistableReduction.LevelIdeals
