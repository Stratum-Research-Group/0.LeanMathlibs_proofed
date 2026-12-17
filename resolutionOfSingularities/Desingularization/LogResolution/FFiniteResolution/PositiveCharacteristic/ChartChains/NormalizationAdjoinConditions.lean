import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.CellDecomposition
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable (k : Type u) [Field k]

def LocalRingOfNormalizationAdjoinTrans : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (S₁ S₂ : Set K) (y R₂ : Subalgebra k K),
  y ∈ spec (GlobalPresentations.normalization (Algebra.adjoin k S₁)) → R₂ ∈ spec (GlobalPresentations.normalization (Algebra.adjoin k ((y : Set K) ∪ S₂))) →
  R₂ ∈ spec (GlobalPresentations.normalization (Algebra.adjoin k (S₁ ∪ S₂)))

def IndependentVarsAppend : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {j s : ℕ}
  (K₀ : IntermediateField k K) (χ : Fin j → K) (i : K →ₐ[k] K') (v : Fin s → K'),
  IsPureTranscendentalBy K₀.val χ → IsPureTranscendentalBy i v → IsPureTranscendentalBy (K₀.map i).val (Fin.append (fun a => i (χ a)) v)

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
