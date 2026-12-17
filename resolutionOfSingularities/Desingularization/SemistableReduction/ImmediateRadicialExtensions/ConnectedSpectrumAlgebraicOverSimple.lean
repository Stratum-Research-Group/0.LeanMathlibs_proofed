import Desingularization.SemistableReduction.ImmediateRadicialExtensions.ConnectedTensorSpectrumImmediate
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.DenseOrthonormalFamilies
universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumSimpleExtension
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

variable (p : ℕ)

def IsConnectedSpectrumOfAlgebraicOverSimple : Prop :=
  ∀ (C N : Type u) [NormedField C] [NormedField N] [IsUltrametricDist N] [NormedAlgebra C N] (a : N),
    IsCompleteAlgClosedBase p C → Desingularization.AbsorbingWords.SphericallyComplete C →
    (∀ x : N, IsAlgebraic (IntermediateField.adjoin C {a}) x) → IsConnectedTensorSpectrum C N

variable {p}

theorem connAtOfSimpleAlgebraic_of_algebraicOverSimple [Fact p.Prime] (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) (hMax : IsConnectedSpectrumOfAlgebraicOverSimple.{u} p) :
    ConnAtOfSimpleAlgebraic.{u} p := by
  intro C N _ _ _ _ a hC hcase halg
  rcases hcase with hsph | him
  · exact hMax C N a hC hsph halg
  · exact isConnectedTensorSpectrum_of_immediate hAm hAmb a hC him halg

end Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumSimpleExtension
