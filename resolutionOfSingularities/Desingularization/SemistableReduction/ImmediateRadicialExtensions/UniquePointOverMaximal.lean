import Desingularization.SemistableReduction.ImmediateRadicialExtensions.TypeTwoPointsConnected
universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields

theorem isConnectedSpectrumTypeTwo_of_uniquePointOverMax {p : ℕ} (hO : RestrictionOpenOfSeparable.{u}) (h1 : UniquePointOverMax.{u} p) : ConnectedSpectrumSimpleExtension.IsConnectedSpectrumTypeTwo.{u} p :=
  TypeTwoPoints.isConnectedSpectrumTypeTwo hO h1

theorem connAtOfSimpleAlgebraic_of_uniquePointOverMax {p : ℕ} [Fact p.Prime] (hO : RestrictionOpenOfSeparable.{u}) (h1 : UniquePointOverMax.{u} p) :
    ConnAtOfSimpleAlgebraic.{u} p :=
  connAtOfSimpleAlgebraic_of_isConnectedSpectrumTypeTwo amalgamationProperty exists_ambient_algClosed_valuedField (isConnectedSpectrumTypeTwo_of_uniquePointOverMax hO h1)

end Desingularization.SemistableReduction.AlgClosedValuedFields
