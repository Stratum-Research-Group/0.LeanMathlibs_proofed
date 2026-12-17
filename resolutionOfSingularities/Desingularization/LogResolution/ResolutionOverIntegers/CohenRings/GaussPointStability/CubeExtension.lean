import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LiftSupportInCube
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.CubeLiftCenter
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.UntiltTubeBoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeFrame
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.IdealNormPullToExtension
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent 
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [FaithfulSMul k K'] [Field K'']
  [Algebra k K''] [FaithfulSMul k K''] [Algebra K' K''] [IsScalarTower k K' K'']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.isLocalSubalgebra_and_dominates_of_mem_cube (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {X : PointSpace k K'} {π : IdealSheaf k K'} {c₀ : ℕ} {μ : K''} {R' : Subalgebra k K''}
    (h : R' ∈ cube X π c₀ μ) : IsLocalSubalgebra R' ∧ ∃ R ∈ X, Dominates (comapBase R') R := by
  obtain ⟨⟨R₁, hR₁, j, -, -, A, -, hspec, hdom⟩, -⟩ := h
  obtain ⟨-, R, hR, hd⟩ := CubeVariety.isLocalSubalgebra_and_exists_dominates_of_mem_productAffineLine hB hR₁
  refine ⟨(hB.spec_iff.1 hspec).1, R, hR, ?_⟩
  exact CubeVariety.dominates_trans (CubeVariety.dominates_comapBase hdom) hd
end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.untiltFieldNorm_teichmullerUntilt (V : PerfectCompleteValuation p O) (hCy : UntiltFieldIsValued V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (c : O) :
    untiltFieldNorm V ξ (teichmullerUntilt V ξ c) = V.v c := by
  unfold teichmullerUntilt
  rw [(hCy ξ hξ).2.2.2.2.2.1, (hCy ξ hξ).1, ((Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) ξ hξ).1]
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra
