import Desingularization.LogResolution.StableChartRefinement.AdjoinImageGenerators
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace PushedChart
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem pushDownChartExists_of_chart_denOver_henselization (hC : ExistsPushedChart (X := X) (Y := Y)) (hD : PushedChartDenOver (X := X) (Y := Y)) (hL : PushedChartHenselizationContains (X := X) (Y := Y)) :
    PushDownChartExists (X := X) (Y := Y) := by
  classical
  intro Z j hj hB hc hΩ hk hIF hVF hGa A₂ C₂' A₂' hA₂ hC₂ hP hx h1' h2'
  have hZ : StandingAssumptions Z := ⟨hB, hc, hΩ, hk, hIF⟩
  haveI := hk
  obtain ⟨H₀, hG⟩ := existsGenerators Z
  obtain ⟨H1, h1⟩ := hC Z j hj hZ A₂ C₂' A₂' ⟨hA₂, hC₂, hP, hx⟩ H₀ hG
  obtain ⟨H2, h2⟩ := hD Z j hj hZ H₀ hG
  obtain ⟨H3, h3⟩ := hL Z j hj hZ hVF hGa A₂ C₂' A₂' hA₂ hC₂ hP hx h1' h2' H₀ hG
  refine ⟨H₀, H1 ∪ H2 ∪ H3, hG, fun c ϑ hT hK => ?_⟩
  have k1 : PreservesNormsOn Z H1 ϑ := fun h hh => hK h (by simp [hh])
  have k2 : PreservesNormsOn Z H2 ϑ := fun h hh => hK h (by simp [hh])
  have k3 : PreservesNormsOn Z H3 ϑ := fun h hh => hK h (by simp [hh])
  obtain ⟨C', hR, hX⟩ := h1 c ϑ hT k1
  obtain ⟨l1, l2, l4⟩ := h3 c ϑ hT k3 C' hR hX
  exact ⟨C', hR, hX, l1, l2, h2 c ϑ hT k2 C' hR hX, l4⟩

end PushedChart
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall
