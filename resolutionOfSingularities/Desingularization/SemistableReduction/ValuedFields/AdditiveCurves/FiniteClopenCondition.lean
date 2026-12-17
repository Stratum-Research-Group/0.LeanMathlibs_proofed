import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.GlobalFrames
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.GeometricConnectedness
open scoped NNReal TensorProduct

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames
variable (p : ℕ)

def ClopenOfFinite : Prop :=
  ∀ (C N : Type u) [NormedField C] [IsUltrametricDist C] [CompleteSpace C]
    [NormedField N] [IsUltrametricDist N] [CompleteSpace N] [NormedAlgebra C N] [CharP C p]
    (U : Set (N ⊗[C] N → ℝ)), (∀ r : ℝ, 0 ≤ r → ∃ c : C, ‖c‖ = r) →
    IsClopen ((↑) ⁻¹' U : Set (specPair C N N)) → (fun z => ‖Algebra.TensorProduct.lmul' C z‖) ∈ U →
    ∃ s : Finset N, (∀ a ∈ s, IsSeparable C a) ∧
      ∀ x ∈ specPair C N N, (∀ a ∈ s, x (a ⊗ₜ 1 - 1 ⊗ₜ a) = 0) → x ∈ U

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames
