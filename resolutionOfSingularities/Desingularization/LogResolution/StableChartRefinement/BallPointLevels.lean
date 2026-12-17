import Desingularization.LogResolution.StableChartRefinement.BallPointExtension
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace BallPoints
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

namespace SecondChartExtension

theorem mem_pointLevel_six_of_isRestrictionSecondChart {P₁ : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω} (h : IsRestrictionSecondChart X P₁) : P₁ ∈ X.Lev 6 := by
  obtain ⟨h, π, hπ, rfl⟩ := h
  exact X.lev_top h π hπ

end SecondChartExtension

open Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints.SecondChartExtension in
theorem ballPointsInLevel_of_thetaBallPointsExtend (hT : ThetaBallPointsExtend (X := X) (Y := Y)) : BallPointsInLevel (X := X) (Y := Y) := by
  have hQ := ballPointsExtend (X := X) (Y := Y)
  intro Z j hr D H₀ hc
  obtain ⟨H1, e1⟩ := hQ Z j hr D H₀ hc
  obtain ⟨H2, e2⟩ := hT Z j hr D H₀ hc
  classical
  refine ⟨H1 ∪ H2, fun c ϑ C' S hG hn Q hQ' => ?_⟩
  obtain ⟨π, hπ⟩ := hQ'
  have q := e1 c ϑ C' S hG (fun h hh => hn h (Finset.mem_union_left _ hh)) Q π hπ
  have t := e2 c ϑ C' S hG (fun h hh => hn h (Finset.mem_union_right _ hh)) Q π hπ q.1 q.2
  have q1 : IsRestrictionSecondChart X Q.1 := by
    obtain ⟨π₂, hπ₂, he, -⟩ := q.1
    exact ⟨centerSubalgebraAdjoin_firstChart_le_secondChart X, π₂, hπ₂, he⟩
  have hL : D.Lev = levelSet Z := hc.1
  have hΘ : D.Θ = thetaMap Z true := hc.2.1
  refine ⟨?_, ?_⟩
  · rw [hL]; exact ⟨mem_pointLevel_six_of_isRestrictionSecondChart q1, q.2⟩
  · rw [hL, hΘ]; exact ⟨mem_pointLevel_six_of_isRestrictionSecondChart t, q.2⟩

end BallPoints
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall
