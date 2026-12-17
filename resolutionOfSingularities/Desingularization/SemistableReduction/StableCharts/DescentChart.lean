import Desingularization.SemistableReduction.StableCharts.StableRefinementOfBallLifting
import Desingularization.SemistableReduction.StableCharts.GaussBaseField
import Desingularization.SemistableReduction.EquivariantFamilies.LargeCompleteField
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.EquivariantActions Desingularization.AbsorbingWords Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace UnitBallLifting

theorem exists_descentChart_of_dynamics
    (hD : UnderStandingHypotheses.{u} fun k κ _ _ _ p => ∀ (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → IsometricFamily K a) (nA : ℕ) (ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTowerData p K a FF ℓA) (Y : PushedValuation X),
      Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation _) K) → IsGaussTuple (normValuation _) K.val a 1 → ExistsDynamics (X := X) (Y := Y))
    (hS : UnderStandingHypotheses.{u} fun k κ _ _ _ p => ∀ (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → IsometricFamily K a) (nA : ℕ) (ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTowerData p K a FF ℓA) (Y : PushedValuation X),
      Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation _) K) → IsGaussTuple (normValuation _) K.val a 1 → ExistsSpecializationAndChart (X := X) (Y := Y))
    (hT : UnderStandingHypotheses.{u} fun k κ _ _ _ p => ∀ (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → IsometricFamily K a) (nA : ℕ) (ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTowerData p K a FF ℓA) (Y : PushedValuation X),
      Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation _) K) → IsGaussTuple (normValuation _) K.val a 1 → ExistsStableToricRefinement (X := X) (Y := Y))
    (hC2 : UnderStandingHypotheses.{u} fun k κ _ _ _ p => ∀ (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → IsometricFamily K a) (nA : ℕ) (ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTowerData p K a FF ℓA) (Y : PushedValuation X),
      Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation _) K) → IsGaussTuple (normValuation _) K.val a 1 → ExistsProductChartOfMonomials (X := X) (Y := Y))
    (hGI : UnderStandingHypotheses.{u} fun k κ _ _ _ p => ∀ (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → IsometricFamily K a) (nA : ℕ) (ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTowerData p K a FF ℓA) (Y : PushedValuation X),
      Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation _) K) → IsGaussTuple (normValuation _) K.val a 1 → ∀ Z : LaterGaussExtension Y, IsGenericParameter Z (identityPoint Z) (Y.s' / fun _ => Y.u))
    (hPointsExtend : UnderStandingHypotheses.{u} fun k κ _ _ _ _ => PointsExtendToHenselization k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hTP : UnderStandingHypotheses.{u} fun k κ _ _ _ _ => PointsExtendToToricRefinement k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hStabilityCriteria : UnderStandingHypotheses.{u} fun k κ _ _ _ _ => StabilityCriteriaHold k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hP1 : UnderStandingHypotheses.{u} fun k κ _ _ _ _ => ExistsProductChart k (Desingularization.AbsorbingWords.RealHahnSeries κ)) : ExistsDescentChartOfLaterExtension.{u} := by
  intro k κ _ _ _ _ _ p _ _ hinf K hvff N a _ ha n FF nA ℓA X Y Z hOK hstar J A₂ hA₂ hC₂A hJ hΘp hTor Ψ hΨ
  obtain ⟨j, hj⟩ := hstar
  obtain ⟨hB, hcomp⟩ := largeAndComplete.{u} k κ p hinf
  haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  haveI := hcomp
  exact exists_stableRefinement_of_hasBallLifting hB (Fact.out) ‹CharP k p› (hD k κ p hinf K N a n FF nA ℓA X Y hvff ha)
    (hS k κ p hinf K N a n FF nA ℓA X Y hvff ha) (hT k κ p hinf K N a n FF nA ℓA X Y hvff ha)
    (hC2 k κ p hinf K N a n FF nA ℓA X Y hvff ha) isGaussTuples (hGI k κ p hinf K N a n FF nA ℓA X Y hvff ha)
    (hPointsExtend k κ p hinf) (hTP k κ p hinf) (hStabilityCriteria k κ p hinf) (hP1 k κ p hinf) hvff ha Z hOK j hj J A₂ hA₂ hC₂A hJ hΘp hTor Ψ hΨ

end UnitBallLifting
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
