import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.FlatHypotheses
import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialStructureTransfer
import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.RegularQuotientOfEtale
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.DenominatorIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.DenominatorIdealSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundaryHypothesesSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentIntegrallyClosed
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentMonomialIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentToricFaceDuality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialAdjoinNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialAdjoinNormalizationSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialFractions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientIsDomain
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricFaceDuality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChartSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.BaseChangeCharZero
open scoped BigOperators

section

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.toroidalChartBaseChange_of_charZero (k : Type u) [CommRing k] [IsDomain k] [IsNoetherianRing k] [CharZero k] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChartBaseChange k := by
  have hTD : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.ToricFaceDuality := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.toricFaceDuality
  have hLN : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.LaurentLocalizationIntegrallyClosed k := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.laurentLocalizationIntegrallyClosed k
  have hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.QuotientIsRegularOfEtale k := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.quotientIsRegularOfEtale k
  have hLI : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.LaurentMonomialsLinearIndependent.{u} := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.laurentMonomialsLinearIndependent
  intro K _ _ _ A p r Q e α hp hpu hpm hA T l K' _ _ _ _ t ht hadj Q' hQ'T hQ hα' e'' he'' A' hA'
  subst he''
  subst hA'
  haveI : FaithfulSMul k K' := by
    rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq k K K']
    exact (algebraMap K K').injective.comp
      ((faithfulSMul_iff_algebraMap_injective k K).mp inferInstance)
  have hp0 : (p : k) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.FlatHypothesesOfEtaleHypotheses k := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.flatHypothesesOfEtaleHypotheses_of_regular k @hR
  have hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChartMonomialStructure k := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialStructure_of_quotientIsDomain_of_regular k (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.quotientIsDomainWithMonomialValuations k) @hR
  let T' := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeToricChart T hQ t inferInstance inferInstance hp0 hpm hQ'T hα' hE hLI ht
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.mem_adjoinMonomials_of_isIntegral T t hA.2.2 hA.2.1 hLN hTD hM hp hpu hpm hQ'T hα' ht hadj T'
  refine ⟨⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.adjoinMonomials_fg A hA.1 Q' hQ'T.1 _, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.exists_eq_div_adjoinMonomials A e t hA.2.1 hQ'T hα' hadj, hN⟩, ⟨T'⟩, ?_⟩
  intro Q'' hle hsat
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.adjoinMonomials_eq_normalization A Q' Q'' _ hN hle hsat

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.BaseChangeCharZero
