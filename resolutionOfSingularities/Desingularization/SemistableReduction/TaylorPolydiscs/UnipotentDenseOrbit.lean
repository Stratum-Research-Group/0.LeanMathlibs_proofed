import Desingularization.SemistableReduction.TaylorPolydiscs.InvariantPolynomialRing
universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs

theorem existsCentralAdditiveGroupAction_of_oneParameterSubgroup {p : ℕ} (hU : Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames.ExistsOneParameterSubgroupInClosure.{u} p) : ExistsCentralAdditiveGroupAction.{u} p :=
  UnipotentInvariants.existsCentralAdditiveGroupAction hU

theorem unipotentDenseOrbitIsPolynomialRing {p : ℕ} [Fact p.Prime] (hC : ExistsCentralAdditiveGroupAction.{u} p) : UnipotentDenseOrbitIsPolynomialRing.{u} p :=
  UnipotentInvariants.unipotentDenseOrbitIsPolynomialRing_of_existsCentralAdditiveGroupAction hC

end Desingularization.SemistableReduction.UniversalPolydiscs
