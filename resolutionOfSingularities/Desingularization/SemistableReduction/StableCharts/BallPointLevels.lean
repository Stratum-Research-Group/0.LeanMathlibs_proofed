import Desingularization.SemistableReduction.StableCharts.BallPointExtension
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace Specialization
namespace GenericBallPoints
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

namespace BallPointLevels

theorem mem_pointLevel_six_of_isRestrictionOfPoint {P₁ : productChartRing X.C₁ a →ₐ[k] Ω} (h : IsRestrictionOfPoint X P₁) : P₁ ∈ X.Lev 6 := by
  obtain ⟨h, π, hπ, rfl⟩ := h
  exact X.lev_top h π hπ

end BallPointLevels

open Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization.GenericBallPoints.BallPointLevels in
theorem ballPointsInLevelSix_of_thetaOfBallPointExtends (hT : ThetaOfBallPointExtends (X := X) (Y := Y)) : BallPointsInLevelSix (X := X) (Y := Y) := by
  have hQ := ballPointExtendsWithNorms (X := X) (Y := Y)
  intro Z j hr D H₀ hc
  obtain ⟨H1, e1⟩ := hQ Z j hr D H₀ hc
  obtain ⟨H2, e2⟩ := hT Z j hr D H₀ hc
  classical
  refine ⟨H1 ∪ H2, fun c ϑ C' S hG hn Q hQ => ?_⟩
  obtain ⟨π, hπ⟩ := hQ
  have q := e1 c ϑ C' S hG (fun h hh => hn h (Finset.mem_union_left _ hh)) Q π hπ
  have t := e2 c ϑ C' S hG (fun h hh => hn h (Finset.mem_union_right _ hh)) Q π hπ q.1 q.2
  have q1 : IsRestrictionOfPoint X Q.1 := by
    obtain ⟨π₂, hπ₂, he, -⟩ := q.1
    exact ⟨firstChart_productChartRing_le_secondChart X, π₂, hπ₂, he⟩
  have hL : D.Lev = levelSet Z := hc.1
  have hΘ : D.Θ = actParameter Z true := hc.2.1
  refine ⟨?_, ?_⟩
  · rw [hL]; exact ⟨mem_pointLevel_six_of_isRestrictionOfPoint q1, q.2⟩
  · rw [hL, hΘ]; exact ⟨mem_pointLevel_six_of_isRestrictionOfPoint t, q.2⟩

end GenericBallPoints
end Specialization
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
