import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.MonomialBlowupOpens
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable (k : Type u) [CommRing k]

def ProdAffineSpaceIsNormalVariety : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K'] (X : PointSpace k K) (l : ℕ) (v : Fin l → K'),
  IsNormalVariety X → AlgebraicIndependent K v → IntermediateField.adjoin K (Set.range v) = ⊤ →
  IsNormalVariety (prodAffineSpace X v) ∧ ∀ A, IsNormalAffineChart A → spec A ⊆ X →
    IsNormalAffineChart (Algebra.adjoin k (((mapToExtensionField (K' := K') A : Subalgebra k K') : Set K') ∪ Set.range v))

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
