import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData.NaturalChartData
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.ZeroSectionRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.ZeroSectionQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.Defs
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.HasNaturalLift {p : ℕ} [Fact p.Prime] {n nB l N : ℕ} {S SB : Type u} [CommRing S] [CommRing SB]
    {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB} (B : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.BaseChartLift p CB l C) {S₁ : Type u} [CommRing S₁]
    (G₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.EtaleDeformationData p B N S₁) : Prop :=
  ∃ (g : S₁) (tS : S →+* Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g))
    (uu : Fin n → Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g)),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection G₀ g = 1 ∧ tS (C.equation p) = 0 ∧
    (∀ sB, tS (B.L.Φ sB) = algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ψ sB))) ∧
    (∀ i ∈ C.xs, IsUnit (uu i) ∧
      tS (C.coord i) = algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ι₁ (C.coord i))) * uu i) ∧
    (∀ s, ∃ (z : S₁) (m : ℕ), tS s * algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g) ^ m =
      algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) z) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection G₀ z = Ideal.Quotient.mk _ s) ∧
    (∀ i ∈ C.xs, ∃ (z : S₁) (m : ℕ), uu i * algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g) ^ m =
      algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) z) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection G₀ z = 1)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.Defs
