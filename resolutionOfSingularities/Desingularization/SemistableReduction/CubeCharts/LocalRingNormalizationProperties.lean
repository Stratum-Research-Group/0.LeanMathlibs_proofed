import Desingularization.SemistableReduction.PolydiscInvariance.CubeCellDecomposition
open scoped BigOperators
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable (k : Type u) [Field k]

def NormalizeLocalRingTrans : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (S₁ S₂ : Set K) (y R₂ : Subalgebra k K),
  y ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (Algebra.adjoin k S₁)) → R₂ ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((y : Set K) ∪ S₂))) →
  R₂ ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (Algebra.adjoin k (S₁ ∪ S₂)))

def VarsMapAppend : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {j s : ℕ}
  (K₀ : IntermediateField k K) (χ : Fin j → K) (i : K →ₐ[k] K') (v : Fin s → K'),
  IsPureTranscendentalExtension K₀.val χ → IsPureTranscendentalExtension i v → IsPureTranscendentalExtension (K₀.map i).val (Fin.append (fun a => i (χ a)) v)
end Desingularization.SemistableReduction.CubeTranslations
