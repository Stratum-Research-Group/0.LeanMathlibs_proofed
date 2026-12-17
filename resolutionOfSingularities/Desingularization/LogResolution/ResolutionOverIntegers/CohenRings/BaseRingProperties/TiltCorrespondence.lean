import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.CorrespondenceOfFrobeniusLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.NormalCompletion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.GRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.OpenRegularLocus
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
  {Λ κ : Type u} [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p] {red₀ : Λ →+* κ} {e m : ℕ}
  {s₀ : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : FrobeniusLiftBase Λ p κ red₀ s₀ t φ)

include hB in
theorem normalCompletion : NormalCompletion Λ :=
  have := hB.noeth
  normalCompletion_of_isGRing Λ (fun B _ _ _ => isGRing_of_finiteType hB B) (hasOpenRegularLocusOfFiniteType_of_frobeniusLiftBase hB)

theorem sncIffTiltSncOnChartOfBoundedSeminorms : SncIffTiltSncOnChartOfBoundedSeminorms V Λ κ hB := sncIffTiltSncOnChart_of_frobeniusLiftBase V hB (normalCompletion hB)

theorem existsSncCoordsSameNormsOnChart : ExistsSncCoordsSameNormsOnChart V Λ κ hB := existsSncCoordsSameNormsOnChart_of_frobeniusLiftBase V hB (normalCompletion hB)

theorem unitBallCorrespondenceInTiltPair : UnitBallCorrespondenceInTiltPair V Λ κ hB := unitBallCorrespondenceInTiltPair_of_frobeniusLiftBase V hB (normalCompletion hB)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
