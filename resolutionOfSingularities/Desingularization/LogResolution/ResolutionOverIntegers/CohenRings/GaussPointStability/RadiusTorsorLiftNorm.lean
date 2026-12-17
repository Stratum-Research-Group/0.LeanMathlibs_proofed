import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RadiusTorsorQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorLiftTube end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorLiftTube
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RadiusTorsorLifts
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorLiftTube
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra
universe u

variable (k : Type u) [CommRing k]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RadiusTorsorLifts.RadiusTorsorLiftMemTubeAndNormEq [IsLocalRing k] : Prop := ∀ (K' K'' : Type u) [Field K'] [Algebra k K'] [FaithfulSMul k K'] [Field K'']
  [Algebra k K''] [FaithfulSMul k K''] [Algebra K' K''] [IsScalarTower k K' K'']
  (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
  (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k) (t : Fin mt → k) (φ : k →+* k),
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ →
  ∀ (j : ℕ) (F : EquivariantBoundaryVariety k K' j) (F'' : EquivariantBoundaryVariety k K'' (j + 1)) (Dd : IdealSheaf k K') (r : ℕ) (T : K'')
  (hT : Transcendental K' T), UntiltFieldIsValued V → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F t → 0 < r → IsBoundaryRadiusTorsor F Dd r T F'' →
  ∀ P ∈ untiltTube (V := V) (t := t) F F.X, ∀ (c : O) [IsDomain (UntiltRing V P.ξ)], c ≠ 0 →
    ((V.v c : NNReal) : ℝ) ^ r = untiltIdealNorm F.X F.π P →
    extendByTranscendental P T hT (teichmullerUntilt V P.ξ c) ∈ untiltTube F'' F''.X ∧ untiltIdealNorm F''.X F''.π (extendByTranscendental P T hT (teichmullerUntilt V P.ξ c)) = untiltIdealNorm F.X F.π P

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RadiusTorsorLifts
