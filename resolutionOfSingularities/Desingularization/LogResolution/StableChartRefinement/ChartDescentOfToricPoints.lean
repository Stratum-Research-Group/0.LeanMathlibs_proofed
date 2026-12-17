import Desingularization.LogResolution.StableChartRefinement.AffineModelCenterToHenselization
import Desingularization.LogResolution.StableChartRefinement.GaussBaseField
import Desingularization.LogResolution.HahnFieldEmbeddings.LargeHahnField
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace UnitBallMoves

theorem hasChartDescent_of_henselianAndToricPoints
    (hD : StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
      IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation _) K.val a 1 → DynamicsExists (X := X) (Y := Y))
    (hS : StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
      IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation _) K.val a 1 → SpecialisationWithChartsExists (X := X) (Y := Y))
    (hT : StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
      IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation _) K.val a 1 → StableToricRefinementExists (X := X) (Y := Y))
    (hC2 : StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
      IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation _) K.val a 1 → ExistsRefinedSecondChart (X := X) (Y := Y))
    (hGI : StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
      IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation _) K.val a 1 → ∀ Z : GaussExtension Y, IsGenericParam Z (identityPoint Z) (Y.s' / fun _ => Y.u))
    (hPointsExtend : StandingHypotheses.{u} fun k κ _ _ _ _ => PointsExtendToHenselization k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hTP : StandingHypotheses.{u} fun k κ _ _ _ _ => PointsExtendToToricRefinement k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hStabilityCriteria : StandingHypotheses.{u} fun k κ _ _ _ _ => StabilityProperties k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hP1 : StandingHypotheses.{u} fun k κ _ _ _ _ => ExistsProductChart k (Desingularization.AbsorbingWords.RealHahnSeries κ)) : HasChartDescent.{u} := by
  intro k κ _ _ _ _ _ p _ _ hinf κg K hvff N a _ ha n FF nA ℓA X Y Z hOK hstar J A₂ hA₂ hC₂A hJ hΘp hTor Ψ hΨ
  obtain ⟨j, hj⟩ := hstar
  obtain ⟨hB, hcomp⟩ := hahnFieldIsLargeComplete.{u} k κ p hinf
  haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  haveI := hcomp
  exact of_isAffineModel_of_mapsCenterToHenselization hB (Fact.out) ‹CharP k p› (hD k κ p hinf κg K N a n FF nA ℓA X Y hvff ha)
    (hS k κ p hinf κg K N a n FF nA ℓA X Y hvff ha) (hT k κ p hinf κg K N a n FF nA ℓA X Y hvff ha)
    (hC2 k κ p hinf κg K N a n FF nA ℓA X Y hvff ha) gaussTuplesOfAdjunctions (hGI k κ p hinf κg K N a n FF nA ℓA X Y hvff ha)
    (hPointsExtend k κ p hinf) (hTP k κ p hinf) (hStabilityCriteria k κ p hinf) (hP1 k κ p hinf) hvff ha Z hOK j hj J A₂ hA₂ hC₂A hJ hΘp hTor Ψ hΨ

end UnitBallMoves
end ChartDynamics
end Desingularization.LogResolution.PushedBall
