import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CohenStructureTheorem
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.PAdicPBasisLifting
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

theorem existsCoefficientRingHomLift : ExistsCoefficientRingHomLift.{u} :=
  existsCoefficientRingHomLift_of_nilpotentLifting (fun p hp => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PBasisExpansionLifting.nilpotentLiftingOfPAdicPBasisPair.{u, u} p hp)

theorem cohenStructureTheorem_of_existsCohenRing (h1 : ExistsCohenRing.{u}) : CohenStructureTheorem.{u} :=
  cohenStructureTheorem_of_existsCohenRing_of_lift h1 existsCoefficientRingHomLift

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
