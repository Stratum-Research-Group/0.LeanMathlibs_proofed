import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.OpenMovesInUnitBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SncCenterOpenUnitBall
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

section
variable (k : Type u) [CommRing k]

theorem memOpenUnitBallOfSncCenter_of_chartAxioms [IsLocalRing k] (hBase : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsStrictChartWithDimension k)
    (hX : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartPointExtendsAlongChartMap.{u}) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MemOpenUnitBallOfSncCenter k :=
  ClosedUnitBallRing.memOpenUnitBallOfSncCenter k hBase hZ hX nearOnChartOfNearAtCenter

theorem openMovesSameCenterMonomialNorm_and_inOpenUnitBall_of_chartAxioms [IsLocalRing k] (hC : SameGeometricCenterOfOpenMove k) (hS : SupNormMulOnOpenMoves k) (hG : ExistsBoundaryElementConstOnOpenMoves k)
    (hPu : ExistsMoveInvariantIdealOfStableOpen k) (hSch : SchwarzLemmaOnOpenMoves k) (hBase : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsStrictChartWithDimension k)
    (hX : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartPointExtendsAlongChartMap.{u}) : OpenMovesHaveSameCenterAndMonomialNorm k ∧ OpenMovesInOpenUnitBall k :=
  openMovesSameCenterMonomialNorm_and_inOpenUnitBall_of_memOpenUnitBallOfSncCenter k hC hS hG hPu hSch (memOpenUnitBallOfSncCenter_of_chartAxioms k hBase hZ hX)

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
