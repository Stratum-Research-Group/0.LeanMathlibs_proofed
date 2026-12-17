import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LogBlowupUnitLocus
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

variable (k : Type u) [CommRing k]

def QuotientOfHomogeneousChartIsHomogeneousChart : Prop := ∀ (K' K'' : Type u) [Field K'] [Algebra k K'] [FaithfulSMul k K'] [Field K''] [Algebra k K'']
  [FaithfulSMul k K''] [Algebra K' K''] [IsScalarTower k K' K''] (j : ℕ) (G : TorusGrading k K' j)
  (G' : TorusGrading k K'' (j + 1)) (T : K''), Transcendental K' T → IntermediateField.adjoin K' {T} = ⊤ →
  (∀ l f, f ∈ G.pc l → algebraMap K' K'' f ∈ G'.pc (Fin.snoc l 0)) → T ∈ G'.pc (Fin.snoc 0 1) →
  ∀ (B : Subalgebra k K'') (u : K'') (du : Fin (j + 1) → ℤ), IsNormalAffineChart B → G'.IsHomogeneous B → IsUnitIn B u → u ∈ G'.pc du →
    0 < du (Fin.last j) →
    IsNormalAffineChart (comapBase (K := K') B) ∧ G.IsHomogeneous (comapBase (K := K') B) ∧ torusQuotient (K := K') (spec B) = spec (comapBase (K := K') B)

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LogBlowupUnitLocus
