import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.ChartDataOfRegularLocalRing
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.EvaluationSeminorm
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAtCenter.RegularQuotient.LocalizedEquationQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.LogChartHomCast
section
section
open IsLocalRing
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.isStrictNormalCrossingsPrincipal_congr {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb] {π π' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf kb Kb} {R : Subalgebra kb Kb}
    (h : π R = π' R) (hs : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsStrictNormalCrossingsPrincipal π R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsStrictNormalCrossingsPrincipal π' R := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsStrictNormalCrossingsPrincipal _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsSncAt at *
  rw [← h]
  exact hs

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.logChartHomCast {q p n n' : ℕ} {S S' : Type u} [CommRing S] [CommRing S'] {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S'} (h : q = p)
    (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom q C C') : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C' := h ▸ L

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.logChartHomCast_map {q p n n' : ℕ} {S S' : Type u} [CommRing S] [CommRing S'] {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S'}
    (h : q = p) (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom q C C') : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.logChartHomCast h L).Φ = L.Φ := by
  subst h
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.pow_mem_spanIn_of_eq_sum {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb] {R : Subalgebra kb Kb} {T : Finset Kb}
    {g : Kb} {m : ℕ} {c : T → Kb} (he : g ^ m = ∑ f : T, c f * f) (hc : ∀ f, c f ∈ R) : g ^ m ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R (T : Set Kb) := by
  rw [he]
  refine Submodule.sum_mem _ fun f _ => ?_
  have hf : c f * (f : Kb) = (⟨c f, hc f⟩ : R) • (f : Kb) := by
    rw [Subalgebra.smul_def, smul_eq_mul]
  rw [hf]
  exact Submodule.smul_mem _ _ (Submodule.subset_span f.2)

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.LogChartHomCast
