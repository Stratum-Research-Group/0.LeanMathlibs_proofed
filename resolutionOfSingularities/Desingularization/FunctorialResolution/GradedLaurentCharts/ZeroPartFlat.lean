import Desingularization.FunctorialResolution.GradedLaurentCharts.BaseChangeProperties
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalBaseChangeMap
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit
import Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.BaseChangeFlat
import Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.InclusionFlat
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlat
universe u

section

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart_inclusion_flat : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartInclusionFlat.{u} := by
  intro k K _ _ _ r X D t hX ht0 htau hinv hyp
  have ht : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D X t (2 • Pi.single D 1) := ⟨ht0, by simp, htau, hinv⟩
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.zeroPart_inclusion_flat hX ht hyp

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart_baseChange_flat : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartBaseChangeFlat.{u} := by
  intro k K K' _ _ _ _ _ r X D φ B hX hfl ψ hψ hψf
  have h := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.exists_flat_zeroPart_baseChange (D := D) φ B hX hfl ψ
    (fun x => (hψ x).trans (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.ofCoeff_mapRange_eq_coefficientMap φ _)) hψf
  obtain ⟨ψ', h'⟩ := h
  exact ⟨ψ', fun x => (h'.1 x).trans (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.ofCoeff_mapRange_eq_coefficientMap φ _).symm, h'.2⟩

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlat
