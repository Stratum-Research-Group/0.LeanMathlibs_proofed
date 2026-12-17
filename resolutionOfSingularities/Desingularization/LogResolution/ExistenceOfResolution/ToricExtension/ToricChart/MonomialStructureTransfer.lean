import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.Antichains
import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.FlatHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ChartQuotientLift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundaryHypothesesSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FlatToricBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.NonUnitExponents
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.NonUnitExponentsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientMonomialIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ReducedMonomialExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ReducedMonomialExpansionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChartSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialStructureTransfer
open scoped BigOperators
section
universe u

attribute [local instance] _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.algebraMonoidAlgebra

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialStructure_of_quotientMonomialIdeal_of_quotientIsDomain (k : Type u) [CommRing k] [IsDomain k] [IsNoetherianRing k] [CharZero k]
    (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.QuotientMonomialIdealProperties k) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.QuotientIsDomainWithMonomialValuations k) (hReg : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.QuotientIsRegularOfEtale k) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChartMonomialStructure k := by
  intro K _ _ _ A p r Q e α hp _ hpu T R hRA
  obtain ⟨P, hP, rfl⟩ := hRA
  have := hP
  by_cases hu : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α)
  · exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.exists_isReducedMonomialExpansion T P hu, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.exists_valuation_monomialExpansion_eq_inf T P hu, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.exists_eq_unit_mul_unitMonomial_of_dvd_pow T P hu, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.unitMonomial_mem_monomialSpanOfSet_iff T P hu, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.monomialSpanOfSet_inter_eq_and_colon_eq T P hu, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.sum_mem_monomialSpanOfSet_iff T P hu⟩
  · have hαR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P := by
      rw [← T.σmono ⟨α, T.αint.1⟩]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_localizationAt_of_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.evalHom_mem T _)
    have hp0 : (p : k) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have hC := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.flatHypothesesOfEtaleHypotheses_of_regular k hReg Q T.c (p : k) T.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T)
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.etaleToricBoundaryHypotheses_of_mem_nonUnitsIn T P hp0 hpu ⟨hαR, hu⟩)
    exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.exists_monomialExpansion T P hC hB hA, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.exists_monomialValuation_of_linearForm T P hC hB hA, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.eq_unit_mul_unitMonomial_of_pow_div_mem T P hC hB, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.unitMonomial_mem_monomialSpanOfSet_iff_of_quotientMonomialIdealProperties T P hC hA,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.monomialSpanOfSet_inter_and_colon T P hC hA, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.sum_mem_monomialSpanOfSet_iff_of_quotientMonomialIdealProperties T P hC hA⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialStructure_of_quotientIsDomain_of_regular (k : Type u) [CommRing k] [IsDomain k] [IsNoetherianRing k] [CharZero k]
    (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.QuotientIsDomainWithMonomialValuations k) (hReg : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.QuotientIsRegularOfEtale k) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChartMonomialStructure k :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialStructure_of_quotientMonomialIdeal_of_quotientIsDomain k (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.quotientMonomialIdealProperties k) hB hReg

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialStructureTransfer
