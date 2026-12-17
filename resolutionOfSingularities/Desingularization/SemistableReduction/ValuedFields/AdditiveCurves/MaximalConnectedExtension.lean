import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ConnectednessImmediateExtension
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.WindowBases
universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DiskConnectedness
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

variable (p : ℕ)

def ConnectedMaximal : Prop :=
  ∀ (C N : Type u) [NormedField C] [NormedField N] [IsUltrametricDist N] [NormedAlgebra C N] (a : N),
    BaseData p C → Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete C →
    (∀ x : N, IsAlgebraic (IntermediateField.adjoin C {a}) x) → IsConnectedAt C N

variable {p}

theorem isConnected_of_maximal [Fact p.Prime] (hAm : amalgamation.{u}) (hAmb : ambientAlgebraicClosure.{u}) (hMax : ConnectedMaximal.{u} p) :
    IsOneMinusConnected.{u} p := by
  intro C N _ _ _ _ a hC hcase halg
  rcases hcase with hsph | him
  · exact hMax C N a hC hsph halg
  · exact of_isImmediate hAm hAmb a hC him halg

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DiskConnectedness
