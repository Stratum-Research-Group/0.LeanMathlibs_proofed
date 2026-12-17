import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GaussPointAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormLaurent
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentSeminorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] [FaithfulSMul k K']

theorem var_mem_of_mem_space (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} (X' : FrameOverBase F₀ l K') {R : Subalgebra k K'}
    (hR : R ∈ X'.F.X) (i : Fin l) : X'.v i ∈ R := by
  obtain ⟨I, -, -, -, hopen⟩ := X'.exists_isOpenSubspace_normalizedBlowup
  obtain ⟨R₁, hR₁, -, -, -, -, -, -, hdom⟩ := hopen.1 hR
  obtain ⟨A, -, -, hR₁A⟩ := hR₁
  exact hdom.1 ((hB.spec_iff.1 hR₁A).2.1 (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)))
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentSeminorm
