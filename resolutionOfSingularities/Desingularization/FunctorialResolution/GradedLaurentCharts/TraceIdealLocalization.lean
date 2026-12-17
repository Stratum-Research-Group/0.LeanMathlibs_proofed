import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartProperties
import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousRegularParameters
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddParameterGenerates
import Desingularization.FunctorialResolution.GradedLaurentCharts.TwoOddParameters
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.TraceIdealLocalization
universe u

set_option synthInstance.maxHeartbeats 400000

section

open AddMonoidAlgebra IsLocalRing

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal_localization_eq_oddIdeal : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceIdealLocallyEqualsOddIdeal.{u} := by
  intro k K _ _ _ r D R hgr hnoeth P _ hPh d y hyh hrsp htr
  classical
  have hIle := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal_le_traceIdeal D R
  have hodd := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal_localization_eq_span_oddParameters k K r D R hgr hnoeth P hPh (hIle.trans htr) d y hyh hrsp
  apply le_antisymm _ (Ideal.map_mono hIle)
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨x, ⟨f, hf, h, hh, hx⟩, rfl⟩
  by_cases h2 : ∃ j₁ j₂, j₁ ≠ j₂ ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D (y j₁ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D (y j₂ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)
  · obtain ⟨j₁, j₂, hne, ho1, ho2⟩ := h2
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraMap_mem_map_oddIdeal_of_two_odd_parameters P y hrsp hne ho1 ho2 hf hh hx
  · push Not at h2
    by_cases h1 : ∃ j, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)
    · exfalso
      obtain ⟨j, hj⟩ := h1
      have hset : {j' | _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D (y j' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} = {j} := by
        ext j'
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · intro hj'
          by_contra hne
          exact h2 j' j hne hj' hj
        · rintro rfl
          exact hj
      rw [hset, Set.image_singleton] at hodd
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal_not_le_of_odd_parameter_generates P y hyh hrsp hj hodd htr
    · push Not at h1
      have hset : {j' | _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D (y j' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} = ∅ := by
        ext j'
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact h1 j'
      rw [hset, Set.image_empty, Ideal.span_empty] at hodd
      have hf0 : algebraMap R (Localization.AtPrime P) f = 0 := by
        have : algebraMap R (Localization.AtPrime P) f ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R).map (algebraMap R _) :=
          Ideal.mem_map_of_mem _ (Ideal.subset_span hf)
        rwa [hodd, Ideal.mem_bot] at this
      have hf0' : f = 0 :=
        IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors
          (by rw [hf0, map_zero])
      have hx0 : x = 0 := Subtype.ext (by rw [hx, hf0']; simp)
      rw [SetLike.mem_coe, hx0, map_zero]
      exact Ideal.zero_mem _

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.TraceIdealLocalization
