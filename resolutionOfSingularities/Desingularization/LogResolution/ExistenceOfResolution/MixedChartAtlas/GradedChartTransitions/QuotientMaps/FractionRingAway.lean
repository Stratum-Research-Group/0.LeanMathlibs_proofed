import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientMaps.ChartQuotientEquiv
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientMaps.FractionRingAway
section

open DirectSum

universe u

section
variable {p : ℕ} [Fact p.Prime] {n nB l : ℕ} {S SB : Type u} [CommRing S] [CommRing SB] {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S}
  {CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB} {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.BaseChartLift p CB l C} {N : ℕ} {S₁ : Type u} [CommRing S₁] (G₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.EtaleDeformationData p B N S₁) (g₀ : S₁)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientMaps.toFractionRingAway [IsDomain (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))] :
    S₁ →+* FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)) :=
  (algebraMap _ _).comp ((algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))).comp
    (Ideal.Quotient.mk (Ideal.span {G₀.FFn})))

variable [IsDomain (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientMaps.toFractionRingAway_apply (x : S₁) : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientMaps.toFractionRingAway G₀ g₀ x = algebraMap _ _ (algebraMap _
    (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)) (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) x)) := rfl

end

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientMaps.FractionRingAway
