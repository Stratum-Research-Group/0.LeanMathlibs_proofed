import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.MonomialExpansionOfUnit
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FlatLocalMapToToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FlatToricBoundaryHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart

universe u

theorem toricChartMonomialProperties_of_flatToricBoundaryHypotheses (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (hC : FlatToricBoundaryHypothesesOfToricChart.{u}) : ToricChartMonomialProperties Λ := by
  intro p _ κ _ _ red ee m sb t ph hB K _ _ _ A r Q e α _hpu T R hR
  have hR' := hR
  obtain ⟨P, hP, rfl⟩ := hR'
  have hQR : ∀ q ∈ Q, unitMonomial e q ∈ localizationAt A P := fun q hq => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A P (T.emem q hq)
  by_cases hu : IsUnitIn (localizationAt A P) (unitMonomial e α)
  · exact ⟨MonomialIdealExpansion.exists_reducedExpansion_of_isUnitIn _ e hQR T.αint hu, MonomialIdealExpansion.exists_valuation_of_isUnitIn _ e hQR T.αint hu, MonomialIdealExpansion.exists_eq_unit_mul_unitMonomial_of_isUnitIn _ e hQR T.αint hu,
      MonomialIdealExpansion.unitMonomial_mem_monomialSpanOfSet_iff_of_isUnitIn _ e hQR T.αint hu, MonomialIdealExpansion.monomialSpanOfSet_inter_and_colon_of_isUnitIn _ e hQR T.αint hu, MonomialIdealExpansion.sum_mem_monomialSpanOfSet_iff_of_isUnitIn _ e hQR T.αint hu⟩
  · have hN : unitMonomial e α ∈ nonUnitsIn (localizationAt A P) := ⟨hQR α T.αint.1, hu⟩
    obtain ⟨z, hz, hBoundaryPrime, φ, hloc, hflat, hcomp⟩ :=
      existsFlatLocalMapToToricChart Λ p κ red ee m sb t ph hB K A Q e α T _ hR hN
    letI := algebraMonoidAlgebra T.T.toToricFPair
    have H := hC p Q T.S T.T z hBoundaryPrime
    letI : Algebra A (localizationAt A P) :=
      (Subalgebra.inclusion (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A P)).toRingHom.toAlgebra
    haveI : IsLocalization.AtPrime (localizationAt A P) P :=
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalization_atPrime_localizationAt hP (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A P)
    haveI : IsLocalRing (localizationAt A P) := IsLocalization.AtPrime.isLocalRing (localizationAt A P) P
    have hchi : ∀ q : Q, φ ⟨unitMonomial e q, hQR q q.2⟩ = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial ULiftInt.{u} Q (LocalizationQuotient z T.T.definingElement) q := by
      intro q
      rw [hcomp ⟨unitMonomial e q, T.emem q q.2⟩ (hQR q q.2) _ (T.echi q), MonomialIdealExpansion.monomial_localizationQuotient, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial,
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FaceRetraction.algebraMonoidAlgebra_single T.T.toToricFPair q]
    exact ⟨MonomialIdealExpansion.exists_reducedExpansion_at_boundary H _ e φ hflat hQR hchi, MonomialIdealExpansion.exists_valuation_at_boundary H _ e φ hflat hQR hchi,
      MonomialIdealExpansion.exists_eq_unit_mul_unitMonomial_at_boundary H _ e φ hflat hQR hchi T.αint.1, MonomialIdealExpansion.unitMonomial_mem_monomialSpanOfSet_iff_at_boundary H _ e φ hflat hQR hchi,
      MonomialIdealExpansion.monomialSpanOfSet_inter_and_colon_at_boundary H _ e φ hflat hQR hchi, MonomialIdealExpansion.sum_mem_monomialSpanOfSet_iff_at_boundary H _ e φ hflat hQR hchi⟩

theorem toricChartMonomialProperties_of_flatCriterion_of_formallyEtale (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (hL : FlatOfFlatModRegularElement.{u})
    (hE : RegularOfFlatFormallyEtaleOverRegular.{0, u}) : ToricChartMonomialProperties Λ :=
  toricChartMonomialProperties_of_flatToricBoundaryHypotheses Λ (flatToricBoundaryHypothesesOfToricChart_of_flat_regular hL hE)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
