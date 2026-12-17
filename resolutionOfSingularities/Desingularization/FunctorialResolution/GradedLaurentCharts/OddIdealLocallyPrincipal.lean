import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartProperties
import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.IdealBlowupChart
import Desingularization.FunctorialResolution.GradedLaurentCharts.IdealBlowupChartGrading
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.PiElement
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.ChartMonomials
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.EvenWeightElements
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.GeneratorOutsidePrime
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.LocalDivisibility
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.OddWeightGenerator
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceIdealLocalization
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.OddIdealLocallyPrincipal
universe u

section

open AddMonoidAlgebra

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart_oddIdeal_locally_principal_of_localization (hL : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceIdealLocallyEqualsOddIdeal.{u}) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChartOddIdealLocallyPrincipal.{u} := by
  intro k K _ _ _ r R s zG cπ nπ τ Dset dG D _hD hI c n hc hg hgt P _ hPh _hodd
  by_cases hgP : (⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart hg⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) ∈ P
  · have hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R := hI.1
    have hC : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.isGradedSubalgebra_idealBlowupChart hR (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.isHomogeneousIdeal_traceIdeal hR) c n
    have hn := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.odd_weight_of_generator_mem_prime hL hI hc hg hgt P hPh hgP
    have hodd := fun (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (hy : y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) =>
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.isLocallyDivisible_component_of_odd (P := P) hc hR hC hn (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.exists_notMem_isMultipleOfGeneratorPow_two_of_mem_traceIdeal hL hI hc hg P hPh hgP) hy
    have hspan : Ideal.span (algebraMap _ (Localization.AtPrime P) '' _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n)) =
        Ideal.span {algebraMap _ (Localization.AtPrime P) (⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart hg⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n)} := by
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro _ ⟨f', ⟨m, hm, hmo⟩, rfl⟩
        have hd := hodd f' f'.2 m hmo
        rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_component_of_homogeneous _ _ hm] at hd
        exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.algebraMap_mem_span_generator_of_isLocallyDivisible hg hd
      · rw [Ideal.span_le, Set.singleton_subset_iff, ← Ideal.map_span]
        exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.algebraMap_generator_mem_map_oddIdeal hL hI hc hg hgt P hPh hgP
    have hz0 : algebraMap _ (Localization.AtPrime P) (⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart hg⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) ≠ 0 := by
      intro h0
      apply _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.single_ne_zero hc (m := n)
      have e : (⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart hg⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) = 0 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.algebraMap_localization_injective P (by rw [h0, map_zero])
      exact congrArg Subtype.val e
    obtain ⟨j, hj, hjs⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.exists_mem_span_singleton_eq_of_span_image_eq (algebraMap _ (Localization.AtPrime P)) _ hz0 hspan
    exact ⟨j, hj, by rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal, Ideal.map_span, hspan, hjs]⟩
  · exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.oddIdeal_locally_principal_of_generator_notMem hc hg hgt P hgP

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart_oddIdeal_locally_principal : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChartOddIdealLocallyPrincipal.{u} := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart_oddIdeal_locally_principal_of_localization _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal_localization_eq_oddIdeal

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.OddIdealLocallyPrincipal
