import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorPieceFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.CubeExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [FaithfulSMul k K'] [Field K'']
  [Algebra k K''] [FaithfulSMul k K''] [Algebra K' K''] [IsScalarTower k K' K'']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.mem_of_mem_cube (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {X : PointSpace k K'} {π : IdealSheaf k K'} {c₀ : ℕ} {T : K''}
    {R : Subalgebra k K''} (h : R ∈ cube X π c₀ T) : T ∈ R := by
  obtain ⟨⟨R₁, hR₁, j, -, -, A, -, -, hdom⟩, -⟩ := h
  obtain ⟨A', -, -, hsp⟩ := hR₁
  exact hdom.1 ((hB.spec_iff.1 hsp).2.1 (CubeVariety.mem_adjoinElement_self A' T))
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra
