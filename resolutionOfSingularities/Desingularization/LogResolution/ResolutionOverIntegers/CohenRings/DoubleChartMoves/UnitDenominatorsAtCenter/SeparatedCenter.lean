import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.CenterFactorization
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.FactorizationAtCenter Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.SeparatedCenter Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization

theorem existsSeparatedCenter {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations.ExistsCommonCenterOfChartLifts (p := p) (O := O) := by
  intro k K K' _ _ _ _ _ _ _ _ _ κ _ _ red mt t F₀ N l X' V Vp _ _ _ hloc _ hS c₁ c₂ Q j₁ τ₁ j₂ τ₂ _ hL₁ hL₂
  have hC : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp
  obtain ⟨_, _, e0, s0, φ0, hB⟩ := hloc
  have : IsNoetherianRing k := hB.noeth
  obtain ⟨R₁, hR₁, hc₁⟩ := exists_isCenter_mem_spec_of_isChartLift hC c₁ hL₁
  obtain ⟨R₂, hR₂, hc₂⟩ := exists_isCenter_mem_spec_of_isChartLift hC c₂ hL₂
  obtain rfl : R₁ = R₂ := eq_of_isCenter_of_isSeparated hC (isSeparated_of_isOpenSubspace_isBlowupModel hS.2.2.2) Q (c₁.sub hR₁) (c₂.sub hR₂) hc₁ hc₂
  exact ⟨R₁, hR₁, hR₂, fun x hx => ⟨hc₁.1 hx, (hc₁.2 x hx).1⟩, exists_mul_eq_of_mem_of_center hR₁ hc₁, exists_mul_eq_of_mem_of_center hR₂ hc₁⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
