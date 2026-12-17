import Desingularization.LogResolution.UniformizationStates.ImmediateConnectedness
import Desingularization.LogResolution.UniformizationStates.OrthonormalDenseBasis
universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

variable (p : ℕ)

def IsConnectedOfAlgebraicAdjoinSingleton : Prop :=
  ∀ (C N : Type u) [NormedField C] [NormedField N] [IsUltrametricDist N] [NormedAlgebra C N] (a : N),
    IsCompleteAlgClosedBase p C → Desingularization.AbsorbingWords.SphericallyComplete C →
    (∀ x : N, IsAlgebraic (IntermediateField.adjoin C {a}) x) → TensorSpectrumConnected C N

variable {p}

theorem tensorConnectedOfSimpleAdjoin_of_isConnectedOfAlgebraic [Fact p.Prime] (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) (hMax : IsConnectedOfAlgebraicAdjoinSingleton.{u} p) :
    TensorConnectedOfSimpleAdjoin.{u} p := by
  intro C N _ _ _ _ a hC hcase halg
  rcases hcase with hsph | him
  · exact hMax C N a hC hsph halg
  · exact tensorSpectrumConnected_of_immediate hAm hAmb a hC him halg

end Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness
