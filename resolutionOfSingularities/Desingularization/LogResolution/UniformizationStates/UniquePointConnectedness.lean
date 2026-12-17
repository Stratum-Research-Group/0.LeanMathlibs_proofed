import Desingularization.LogResolution.UniformizationStates.GaussSeparableTypeTwo
universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields

theorem connectedOfGaussSeparable_of_uniquePointOverMaximal {p : ℕ} (hO : OpenRestrictionOfFiniteSeparable.{u}) (h1 : UniquePointOverMaximal.{u} p) : SimpleAdjoinConnectedness.ConnectedOfGaussSeparable.{u} p :=
  TypeTwoPoints.connectedOfGaussSeparable hO h1

theorem tensorConnectedOfSimpleAdjoin_of_uniquePointOverMaximal {p : ℕ} [Fact p.Prime] (hO : OpenRestrictionOfFiniteSeparable.{u}) (h1 : UniquePointOverMaximal.{u} p) :
    TensorConnectedOfSimpleAdjoin.{u} p :=
  tensorConnectedOfSimpleAdjoin_of_connectedOfGaussSeparable amalgamationProperty existsIsometricCompleteAlgClosed (connectedOfGaussSeparable_of_uniquePointOverMaximal hO h1)

end Desingularization.LogResolution.AlgClosedValuedFields
