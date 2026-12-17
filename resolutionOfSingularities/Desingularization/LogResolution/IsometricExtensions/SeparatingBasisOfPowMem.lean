import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.IsometricExtensions.HomogeneousPolydiscTangent
import Desingularization.LogResolution.UniformizationStates.AlgClosedValuedFieldReduction
import Desingularization.LogResolution.IsometricExtensions.PBasisReindex
import Desingularization.LogResolution.IsometricExtensions.PBasisOfSubfield
universe u
namespace Desingularization.LogResolution.FiberSystems.GenericTaylorMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {k : Type u} [Field k]

theorem isRelativePBasis_bot_of_isSeparatingBasis {L : Type u} [Field L] [Algebra k L] {n : ℕ} (y : Fin n → L)
    (h : IsSeparatingBasis k y) : IsRelativePBasis (⊥ : IntermediateField k L) y :=
  Desingularization.LogResolution.FiberSystems.PBasisReindex.isRelativePBasis_bot_of_isPBasis y h

end
end Desingularization.LogResolution.FiberSystems.GenericTaylorMap
