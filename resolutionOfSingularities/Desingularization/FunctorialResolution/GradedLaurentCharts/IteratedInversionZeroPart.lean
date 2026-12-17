import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.MonomialPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.SubalgebraComponents
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.GradedNormalCrossings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.MinimalPrimes
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.RootFactorization
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.SquaredPi
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.ZeroPartDegrees
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionZeroPart
universe u

section

open AddMonoidAlgebra

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.iteratedInversion_zeroPart : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientPreservesIteratedInversionInvariant.{u} := by
  intro k K _ _ _ r R s zG cπ nπ τ Dset dG D hD hI hloc
  have hR := hI.1
  have hN := hI.2.1
  have hgood := hI.2.2.1
  have hzh := hI.2.2.2.1
  have hdh := hI.2.2.2.2.1
  have hc := hI.2.2.2.2.2.2.2.1
  have hπ := hI.2.2.2.2.2.2.2.2.1
  have hπcl := hI.2.2.2.2.2.2.2.2.2.1
  have hw := hI.2.2.2.2.2.2.2.2.2.2.1
  have hncc := hI.2.2.2.2.2.2.2.2.2.2.2.1
  have hτ := hI.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hroot := hI.2.2.2.2.2.2.2.2.2.2.2.2.2
  have ht := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.tauData_of_mem hD hτ
  have hu : ∀ D' ∈ Dset, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D' ∈ R := fun D' h => (hτ D' h).2.2.2
  haveI := hN
  refine ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPart_graded hR, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPart_isNoetherianRing hR hN,
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.hasNormalCrossingsAtGradedPrimes_zeroPart hD hR hgood hzh hdh hc hπ hπcl hncc ht hu hroot hloc, ?_, ?_, ?_, ?_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.squaredPi_coeff_ne_zero hc ht.coeff_ne_zero,
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.squaredPi_mem_zeroPart ht hc hπ, ?_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.degrees_vanish_zeroPart hw, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.no_common_minimalPrime_zeroPart hD hI, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.tauData_zeroPart hτ, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.rootFactorization_zeroPart hD ht hc hπ hu hroot⟩
  · intro i
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.contraction_span_homogeneous _ (hzh i)
  · intro D0 hD0
    dsimp only
    by_cases h : D0 = D
    · rw [if_pos h]
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.divisorContraction_span_homogeneous hR hc hπ (hu D hD)
    · rw [if_neg h]
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.contraction_span_homogeneous _ (hdh D0 (fun hm => hD0 (Finset.mem_erase.2 ⟨h, hm⟩)))
  · intro i x hx
    exact hx.1
  · intro D0 _
    dsimp only
    split_ifs
    · exact fun x hx => hx.1
    · exact fun x hx => hx.1
  · intro Q _ hQ
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.squaredPi_mem_iff_contraction_le hR ht hc hπ hzh hπcl Q hQ

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionZeroPart
