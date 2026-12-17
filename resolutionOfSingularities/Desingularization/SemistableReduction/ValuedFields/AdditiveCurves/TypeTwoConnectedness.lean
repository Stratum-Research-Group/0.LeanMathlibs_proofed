import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ConnectednessFiberOverBase
universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves

theorem isConnected_of_isTypeTwo {p : ℕ} [Fact p.Prime] (hAm : amalgamation.{u}) (hAmb : ambientAlgebraicClosure.{u})
    (h2 : DiskConnectedness.typeTwoPoint.{u} p) : IsOneMinusConnected.{u} p :=
  DiskConnectedness.isConnected_fiber_of_base hAm hAmb h2

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves
