import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionComparison.UnramifiedAndSmooth
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.JacobianDefinitions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionComparison.ChartDimensionsEqual
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionComparison.chart_dimensions_eq (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.ChartDimensionsEqual.{u} p := by
  intro s X χ L γ hχ χ' L' γ' hχ' Φ φq φb hO
  obtain ⟨hq, hb, hc, hsm, -⟩ := hO
  have hdb : IsDomain (χ'.S ⧸ Ideal.span {((p : ℕ) : χ'.S)}) := hχ'.1
  have hdq : IsDomain (χ'.S ⧸ Ideal.span {χ'.C.equation p}) := hχ'.2.1
  have hU : φq.FormallyUnramified := by
    have h1 : FormallyUnramified χ'.c := by
      have := χ'.et
      infer_instance
    rw [Category.comp_id] at hc
    rw [hc] at h1
    have h2 := FormallyUnramified.of_comp (Spec.map (CommRingCat.ofHom φq)) χ.c
    exact (HasRingHomProperty.Spec_iff (P := @FormallyUnramified)).1 h2
  have hS : φb.Smooth := (HasRingHomProperty.Spec_iff (P := @Smooth)).1 hsm
  exact le_antisymm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionComparison.chart_dimension_le_of_smooth χ.C χ'.C Φ.Φ p φb hb hS)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionComparison.chart_dimension_le_of_unramified χ.C χ'.C Φ.Φ _ _ Φ.v Φ.v_unit Φ.map_relation φq hq hU)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionComparison.ChartDimensionsEqual
