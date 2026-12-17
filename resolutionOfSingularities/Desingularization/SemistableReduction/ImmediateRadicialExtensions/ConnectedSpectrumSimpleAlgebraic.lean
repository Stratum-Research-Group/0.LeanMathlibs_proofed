import Desingularization.SemistableReduction.ImmediateRadicialExtensions.ConnectedTensorSpectrumSphericallyComplete
universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields

theorem connAtOfSimpleAlgebraic_of_isConnectedSpectrumTypeTwo {p : ℕ} [Fact p.Prime] (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u})
    (h2 : ConnectedSpectrumSimpleExtension.IsConnectedSpectrumTypeTwo.{u} p) : ConnAtOfSimpleAlgebraic.{u} p :=
  Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumSimpleExtension.connAtOfSimpleAlgebraic_of_isConnectedSpectrumTypeTwo hAm hAmb h2

end Desingularization.SemistableReduction.AlgClosedValuedFields
