import Desingularization.FunctorialResolution.GradedLaurentCharts.ConstantFieldAndNormality
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.Conductor
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.MonomialDenominators
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.MultiProjection
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.Integrality
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
import Mathlib
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NormalOfIteratedInversion
universe u

section

open AddMonoidAlgebra

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.integralClosure_eq_self_of_iteratedInversion : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariantImpliesNormal.{u} := by
  intro k K _ _ _ r R s zG cπ nπ τ Dset dG hI hF
  have hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R := hI.1
  have hG := hI.2.2.1
  have hw := hI.2.2.2.2.2.2.2.2.2.2.1
  have hunits := hI.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hu : ∀ D ∈ Dset, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D ∈ R := fun D hD => (hunits D hD).2.2.2
  have hreg : ∀ (P : Ideal R) [P.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P →
      IsRegularLocalRing (Localization.AtPrime P) :=
    fun P _ hP => (hG P hP).1
  refine le_antisymm ?_ ?_
  · intro x hx
    have hxi : IsIntegral R x := (mem_integralClosure_iff _ _).1 hx
    rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.sum_component x]
    refine Subalgebra.sum_mem _ (fun n _ => ?_)
    have hc := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.isIntegral_component R hR hxi n
    by_cases h0 : x.coeff n = 0
    · rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component, h0, single_zero]
      exact R.zero_mem
    · have hn := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.degree_zero_outside_of_isIntegral R hR Dset hw h0 hc
      obtain ⟨m, e, he, hh, hz⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.exists_monomial_denominator R Dset hu hF hn (x.coeff n)
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.mem_of_isIntegral R hR hreg hc he hh hz
  · intro x hx
    exact (mem_integralClosure_iff _ _).2 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.isIntegral_of_mem hx)

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NormalOfIteratedInversion
