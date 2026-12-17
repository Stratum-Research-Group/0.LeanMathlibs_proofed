import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.TorsorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.LocallyTrivialOverCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {Λ K₁ K₂ : Type u} [CommRing Λ] [Field K₁] [Field K₂] [Algebra Λ K₁] [Algebra K₁ K₂] [Algebra Λ K₂]
  [IsScalarTower Λ K₁ K₂]

def productChartRing {r : ℕ} (B₁ : Subalgebra Λ K₁) (I : Finset (Fin r)) (lam X : Fin r → K₂) : Subalgebra Λ K₂ :=
  Algebra.adjoin Λ (((mapToExtensionField (K' := K₂) B₁ : Subalgebra Λ K₂) : Set K₂) ∪
    {x | ∃ i ∈ I, x = lam i ∨ x = (lam i)⁻¹} ∪ {x | ∃ i ∉ I, x = X i ∨ x = (X i)⁻¹})
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
