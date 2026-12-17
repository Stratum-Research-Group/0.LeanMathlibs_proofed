import Desingularization.LogResolution.IsometricExtensions.AlgebraicIndependentGenerators
universe u
namespace Desingularization.LogResolution.FiberSystems

theorem existsCentralAdditiveGroup_of_existsOneParameterSubgroup {p : ℕ} (hU : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.ExistsOneParameterSubgroupOfInfiniteUnitriangular.{u} p) : ExistsCentralAdditiveGroup.{u} p :=
  Desingularization.LogResolution.FiberSystems.UnipotentInvariants.existsCentralAdditiveGroup_of_existsOneParameterSubgroup hU

theorem unipotentDenseOrbitIsPolynomial_of_existsCentralAdditiveGroup {p : ℕ} [Fact p.Prime] (hC : ExistsCentralAdditiveGroup.{u} p) : UnipotentDenseOrbitIsPolynomial.{u} p :=
  Desingularization.LogResolution.FiberSystems.UnipotentInvariants.unipotentDenseOrbitIsPolynomial_of_existsCentralAdditiveGroup hC

end Desingularization.LogResolution.FiberSystems
