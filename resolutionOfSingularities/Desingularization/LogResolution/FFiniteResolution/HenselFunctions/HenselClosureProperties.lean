import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HenselSolution
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.AdicCompletionRepresentative
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitFunctionClosure
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.IdentityPrinciple
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.FiniteFreeMonicEquation
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PresentationExtension
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HenselPullbackClosure
universe u

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

theorem existsUniqueSolution_forall (κ : Type u) [Field κ] : ForallCompleteAlgClosed κ (fun _ _ _ F _ I => ExistsUniqueSolution κ I (F := F)) :=
  forallCompleteAlgClosed_existsUniqueSolution κ

theorem existsAdicCompletionRepresentative_forall (κ : Type u) [Field κ] : ForallCompleteAlgClosed κ (fun _ _ _ F _ I => ExistsAdicCompletionRepresentative κ I (F := F)) :=
  forallCompleteAlgClosed_existsAdicCompletionRepresentative κ

theorem identityPrinciple_forall (κ : Type u) [Field κ] : ForallCompleteAlgClosed κ (fun _ _ _ F _ I => IdentityPrinciple κ I (F := F)) :=
  identityPrinciple_forall_of_existsAdicCompletionRepresentative κ (forallCompleteAlgClosed_existsAdicCompletionRepresentative κ)

theorem closedUnderRingOperations_forall (κ : Type u) [Field κ] : ForallCompleteAlgClosed κ (fun _ _ _ F _ I => ClosedUnderRingOperations κ I (F := F)) :=
  RingOperations.forall_closedUnderRingOperations_of_existsUnique κ (forallCompleteAlgClosed_existsUniqueSolution κ)

theorem henselPullbackClosed_forall (κ : Type u) [Field κ] {p e : ℕ} [Fact p.Prime] [CharP κ p] (t : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorDatum κ p e) :
    ForallCompleteAlgClosed κ (fun _ _ _ F _ I => HenselPullbackClosed κ I t (F := F)) :=
  PullbackClosure.forallCompleteAlgClosed_henselPullbackClosed t (forallCompleteAlgClosed_existsUniqueSolution κ)

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions
