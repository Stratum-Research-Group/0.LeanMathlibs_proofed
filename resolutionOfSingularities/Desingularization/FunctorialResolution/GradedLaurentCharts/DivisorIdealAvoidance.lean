import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartProperties
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.PiAvoidsMinimalPrimes
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.PiElement
import Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.DivisorRadical
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.ChartMonomials
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.ExtendedIdeal
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.DivisorIdealAvoidance
universe u

section

open AddMonoidAlgebra

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart_divisorIdeal_avoids_divisors : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChartDivisorIdealAvoidsDivisors.{u} := by
  intro k K _ _ _ r R s zG cπ nπ τ Dset dG D _hD hI c n hc hg _hgt D' hD' D₀ hD₀ P hP
  have hcπ : cπ ≠ 0 := hI.2.2.2.2.2.2.2.1
  have hπ : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R := hI.2.2.2.2.2.2.2.2.1
  have hnc := hI.2.2.2.2.2.2.2.2.2.2.2.1 D' hD' D₀ hD₀
  have hu : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D' ∈ R := (hI.2.2.2.2.2.2.2.2.2.2.2.2.1 D' hD').2.2.2
  have hPp : P.IsPrime := hP.1.1
  have hπ' := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.single_add_mem (D := D) hπ hg
  have hpi := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.piElement_notMem_minimalPrimes (mul_ne_zero hcπ hc) hπ' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart hu) hP
  have hgP : (⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart hg⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) ∉ P := fun h => hpi (by
    have e : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.piElement hπ' = ⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart hπ⟩ * ⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart hg⟩ := Subtype.ext _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.single_add_eq_mul
    rw [e]; exact P.mul_mem_left _ h)
  let ι : R →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n := (Subalgebra.inclusion _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart).toRingHom
  have hι : ∀ y : R, ι y = ⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart y.2⟩ := fun _ => rfl
  have hQmin : P.comap ι ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D' R cπ nπ).minimalPrimes := by
    refine ⟨⟨Ideal.comap_isPrime ι P, fun x hx => ?_⟩, fun Q' hQ' hQ'Q => ?_⟩
    · obtain ⟨N, h, hh, he⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.memDivisorRadical_of_mem D' hu hx
      exact hP.1.2 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.mem_divisorIdeal_of D' ⟨N, h, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.piInverted_le_piInverted hcπ hc hg hh, he⟩)
    · have := hQ'.1
      have hgQ' : (⟨_, hg⟩ : R) ∉ Q' := fun h => hgP (hQ'Q h)
      have hle : P ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.extendedIdeal (D := D) hc hg Q' :=
        hP.2 ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.extendedIdeal_isPrime hc hg hgQ', _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.divisorIdeal_le_extendedIdeal hcπ hc hπ hg hu hQ'.2⟩
          (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.extendedIdeal_le hc hg hgP (fun y hy => hQ'Q hy))
      intro x hx
      obtain ⟨M, y, hy, hxy⟩ := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.mem_extendedIdeal hc hg Q' _).1 (hle hx)
      have e : x * (⟨_, hg⟩ : R) ^ M = y := Subtype.ext (by
        simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow]; exact hxy)
      have hm : x * (⟨_, hg⟩ : R) ^ M ∈ Q' := by rw [e]; exact hy
      rcases hQ'.1.mem_or_mem hm with h | h
      · exact h
      · exact absurd (hQ'.1.mem_of_pow_mem M h) hgQ'
  intro hle
  apply hnc _ hQmin
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet, Ideal.span_le]
  intro x hx
  show ι x ∈ P
  rw [hι]
  apply hle
  refine Ideal.subset_span ?_
  show (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) c n (dG D₀)
  exact ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart x.2, 0, x, Submodule.subset_span ⟨hx, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart x.2⟩, by simp⟩

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.DivisorIdealAvoidance
