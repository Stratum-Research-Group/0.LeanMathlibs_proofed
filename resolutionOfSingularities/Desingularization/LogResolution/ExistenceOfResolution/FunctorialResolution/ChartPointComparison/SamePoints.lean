import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallRadius.RadiusPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.StrictChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointComparison.NaturalPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.MoveLiftProperties
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData.NaturalChartData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalMoveLifts.MoveLiftUniqueness
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.NaturalChartTranslation
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TeichmullerExpansion.TeichmullerExpansion
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.ChartIsometry
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointComparison.SamePoints
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointComparison.span_eq_and_sub_mem_of_samePoint {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) [IsOpenImmersion χ.c] {j₁ j₂ : χ.S →+* WittVector p O}
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ χ j₁ j₂) :
    Ideal.span {j₁ (χ.C.equation p)} = Ideal.span {j₂ (χ.C.equation p)} ∧ ∀ s, j₂ s - j₁ s ∈ Ideal.span {j₂ (χ.C.equation p)} := by
  obtain ⟨h, hc⟩ := h
  refine ⟨h, fun s => ?_⟩
  rw [← Category.assoc, cancel_mono, ← Spec.map_comp] at hc
  have hc' := Spec.map_injective hc
  have e := congrArg (fun f : CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}) ⟶ _ =>
    f.hom (Ideal.Quotient.mk _ s)) hc'
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, Ideal.quotientMap_mk,
    RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, Ideal.quotEquivOfEq_mk] at e
  rw [← Ideal.Quotient.eq]
  exact e.symm

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointComparison.SamePoints
