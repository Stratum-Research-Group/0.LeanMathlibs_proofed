import Desingularization.FunctorialResolution.GradedLaurentCharts.BlowupDivisors
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartProperties
import Desingularization.FunctorialResolution.GradedLaurentCharts.DivisorIdealAvoidance
import Desingularization.FunctorialResolution.GradedLaurentCharts.IdealBlowupChart
import Desingularization.FunctorialResolution.GradedLaurentCharts.IdealBlowupChartGrading
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddIdealLocallyPrincipal
import Desingularization.FunctorialResolution.GradedLaurentCharts.ParityFactorization
import Desingularization.FunctorialResolution.GradedLaurentCharts.StrictTransformHomogeneity
import Desingularization.FunctorialResolution.GradedLaurentCharts.StrictTransformSets
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupNormalCrossingsOnExceptional
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupPiCondition
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionPreserved
universe u

set_option synthInstance.maxHeartbeats 400000

section

open AddMonoidAlgebra

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowup_preserves_iteratedInversionInvariant_of_parts (hRoot : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChartHasParityFactorization.{u}) (hHst : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChartDivisorIdealAvoidsDivisors.{u}) (hOdd : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChartOddIdealLocallyPrincipal.{u}) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupPreservesIteratedInversionInvariant.{u} := by
  intro k K _ _ _ r R s zG cπ nπ τ Dset dG D hD hI c n hc hz hgJ
  have hI0 := hI
  simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart_eq_idealBlowupChart]
  obtain ⟨hgr, hnoeth, hgood, hzGh, hdGh, hzGR, hdGR, hcπ, hπR, hπZ, hw, -, hunits, -⟩ := hI
  have : IsNoetherianRing R := hnoeth
  have hCgr : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n) := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.isGradedSubalgebra_idealBlowupChart hgr (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.isHomogeneousIdeal_traceIdeal hgr) c n
  refine ⟨⟨hCgr, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.isNoetherianRing_idealBlowupChart R _ c n, ?_, ?_, ?_, ?_, ?_, mul_ne_zero hcπ hc, ?_, ?_,
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart_weight_apply_eq_zero hc hz Dset hw, hHst k K r R s zG cπ nπ τ Dset dG D hD hI0 c n hc hz hgJ, ?_,
    hRoot k K r R s zG cπ nπ τ Dset dG D hD hI0 c n hc hz hgJ⟩,
    hOdd k K r R s zG cπ nπ τ Dset dG D hD hI0 c n hc hz hgJ⟩
  · intro Q hQp hQh
    have := hQp
    by_cases hzQ : (⟨single n c, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart hz⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n) ∈ Q
    · exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowup_local_invariant hgr hgood hzGR hdGR hc hz hgJ Q hQh hzQ
    · exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.hasNormalCrossingsAtPrime_blowupDivisors _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart hgood hzGR hdGR hz (fun x hx => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.exists_mul_pow_mem_of_mem_idealBlowupChart hc hz hx) Q hQh hzQ
  · intro i
    show _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.blowupDivisors (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n) c n zG i))
    induction i using Fin.lastCases with
    | last => rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.blowupDivisors_last]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.isHomogeneousIdeal_idealOfSet_single hCgr (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart hz)
    | cast j => rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.blowupDivisors_castSucc]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.isHomogeneousIdeal_idealOfSet_strictTransformSet hgr hCgr _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart (hzGR j) (hzGh j) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart hz)
  · intro D₀ hD₀
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.isHomogeneousIdeal_idealOfSet_strictTransformSet hgr hCgr _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart (hdGR D₀ hD₀) (hdGh D₀ hD₀) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart hz)
  · intro i
    show _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.blowupDivisors (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n) c n zG i ⊆ _
    induction i using Fin.lastCases with
    | last => rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.blowupDivisors_last, Set.singleton_subset_iff]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart hz
    | cast j => rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.blowupDivisors_castSucc]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet_subset _
  · intro D₀ _
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet_subset _
  · rw [← single_mul_single]
    exact Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart hπR) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart hz)
  · intro Q hQp hQh
    have := hQp
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowup_pi_clause hzGR hπR hπZ hz Q hQh
  · intro D' hD'
    obtain ⟨h1, h2, h3, h4⟩ := hunits D' hD'
    exact ⟨h1, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart h2, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart h3, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart h4⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowup_preserves_iteratedInversionInvariant : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupPreservesIteratedInversionInvariant.{u} := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowup_preserves_iteratedInversionInvariant_of_parts _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart_hasParityFactorization _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart_divisorIdeal_avoids_divisors _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart_oddIdeal_locally_principal

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionPreserved
