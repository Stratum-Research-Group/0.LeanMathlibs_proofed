import Desingularization.LogResolution.UniformizationStates.SphericallyCompleteConnectedness
universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields

theorem tensorConnectedOfSimpleAdjoin_of_connectedOfGaussSeparable {p : ℕ} [Fact p.Prime] (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u})
    (h2 : SimpleAdjoinConnectedness.ConnectedOfGaussSeparable.{u} p) : TensorConnectedOfSimpleAdjoin.{u} p :=
  Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness.tensorConnectedOfSimpleAdjoin_of_connectedOfGaussSeparable hAm hAmb h2

end Desingularization.LogResolution.AlgClosedValuedFields
