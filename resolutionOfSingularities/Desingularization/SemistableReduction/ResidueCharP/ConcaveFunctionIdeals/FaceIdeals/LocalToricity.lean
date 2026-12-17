import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdeals.OrderAlongComponents
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdeals.StratumUniquenessAndFiniteness
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdeals.UnitFaceOfGeneralization
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdeals.RadicalMonomials
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdeals.BoundaryStratification
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdeals.FaceRadicalPrime
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.CommutativeAlgebraAtLevels

open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata

theorem locallyToric_of_faceRadicalPrime {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hD : IsDiscretelyValued vk) (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hK : KrullDomainProperty vk)
    (hGC : LogCharts.LogChartNearGoodPoint vk) (hCG : LogCharts.PointsOfLogChartGood vk) (hMF : LogCharts.MonomialEqUnitMulTerm vk) (hMQ : LogCharts.TermMemMonomialsAndNonUnitIff vk) (hFP : FaceRadicalPrime vk) : BoundaryStratification vk where
  ordF := ord_mul_div_nonneg_and_ord_unit_mul vk
  fin := componentsThrough_finite hB hI hV hK
  div := div_mem_iff_ord_le hB hD hI hV hK
  gen := exists_monomial_ord_eq_zero_iff_le hB hI hV hK hGC hCG hMF hMQ hFP
  face := exists_stratum_le_iff_ord_eq_zero vk hB hV hI hGC hCG hMF hMQ (LogCharts.faceEqUnitFaceOfGeneralization_of_discretelyValuedBaseSubfield vk) hFP
  uniq := eq_of_componentsThrough_eq vk hB hV hI hGC hCG hMF hMQ (LogCharts.noFreeCoordOfRadicalMonomials_of_monomialEqUnitMulTerm vk hB hGC hMF) hK hFP hD
  strata := strata_finite_of_isDiscretelyValued vk hB hV hI hGC hCG hMF hD

theorem isDiscretelyValued_discreteSubfieldOver {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} (L : DiscreteSubfieldOver g B) : IsDiscretelyValued L.valuation := by
  have hne : L.subfieldUniformizer ≠ 0 := fun h => L.ne (congrArg Subtype.val h)
  refine ⟨L.subfieldUniformizer, hne, L.lt, fun c hc => ?_⟩
  obtain ⟨y, hy, hy1, hxy⟩ := L.unif c.1 c.2 hc
  have hq : c / L.subfieldUniformizer = ⟨y, hy⟩ := by
    rw [div_eq_iff hne]
    apply Subtype.ext
    show (c : g.Eb) = y * L.ϖ
    rw [hxy, mul_comm]
  rw [hq]
  exact hy1

theorem locallyToric_discreteSubfield_of_faceRadicalPrime {kk : Type u} [Field kk] {g : RankOneBase kk} [CharZero g.Eb] (h : PropertiesAtAllLevels g) (L : DiscreteSubfield g) (hFP : FaceRadicalPrime L.valuation) : BoundaryStratification L.valuation :=
  locallyToric_of_faceRadicalPrime L.valuation (isDiscretelyValued_discreteSubfieldOver L) (LogChartAxioms.specLocalizationProperties L.valuation (h.openE L) (h.inf L)) (LogChartAxioms.varietyProperties L.valuation (h.openE L) (h.inf L))
    (LogChartAxioms.idealSheafProperties L.valuation (h.openE L) (h.inf L)) (LogChartAxioms.krullDomainProperty L.valuation (h.openE L) (h.inf L))
    (LogChartAxioms.logChartNearGoodPoint L.valuation (h.openE L) (h.inf L)) (LogChartAxioms.pointsOfLogChartGood L.valuation (h.openE L) (h.inf L))
    (LogChartAxioms.monomialEqUnitMulTerm L.valuation (h.openE L) (h.inf L)) (LogChartAxioms.termMemMonomialsAndNonUnitIff L.valuation (h.openE L) (h.inf L)) hFP

theorem locallyToric_discreteSubfield {kk : Type u} [Field kk] {g : RankOneBase kk} [CharZero g.Eb] (h : PropertiesAtAllLevels g) (L : DiscreteSubfield g) : BoundaryStratification L.valuation :=
  locallyToric_discreteSubfield_of_faceRadicalPrime h L (LogCharts.faceRadicalPrime_of_logChartNearGoodPoint L.valuation (LogChartAxioms.specLocalizationProperties L.valuation (h.openE L) (h.inf L)) (LogChartAxioms.logChartNearGoodPoint L.valuation (h.openE L) (h.inf L)))

end Desingularization.SemistableReduction.LevelIdeals
