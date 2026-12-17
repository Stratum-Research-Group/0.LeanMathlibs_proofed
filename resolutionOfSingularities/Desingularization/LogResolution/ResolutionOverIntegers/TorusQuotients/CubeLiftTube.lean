import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ExtensionSupport
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TranscendentalExtensionOfPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltTube
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeFrame
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.IdealNormPullToExtension
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [FaithfulSMul k K'] [Field K'']
  [Algebra k K''] [FaithfulSMul k K''] [Algebra K' K''] [IsScalarTower k K' K'']

theorem isLocalSubalgebra_and_dominates_of_mem_cube (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {X : PointSpace k K'} {π : IdealSheaf k K'} {c₀ : ℕ} {μ : K''} {R' : Subalgebra k K''}
    (h : R' ∈ cube X π c₀ μ) : IsLocalSubalgebra R' ∧ ∃ R ∈ X, Dominates (comapBase R') R := by
  obtain ⟨⟨R₁, hR₁, j, -, -, A, -, hspec, hdom⟩, -⟩ := h
  obtain ⟨-, R, hR, hd⟩ := CubeVariety.isLocalSubalgebra_and_exists_dominates_of_mem_productAffineLine hB hR₁
  exact ⟨(hB.spec_iff.1 hspec).1, R, hR, CubeVariety.dominates_trans (CubeVariety.dominates_comapBase hdom) hd⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension
