import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricExtensionAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BoundaryVarietyAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.JacobianBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.RadiusTorsorFrame
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

instance instHasBoundaryVarietyOfNormalizationFinite (k : Type u) [CommRing k] [IsDomain k] [IsNoetherianRing k] [Fact (NormalizationFinite k)] : HasBoundaryVarietyAxioms k :=
  ⟨ToricExtension.chartAxioms k, ToricExtension.gradingProperties k, ToricExtension.varietyProperties k, ToricExtension.idealSheafProperties k, ToricExtension.integralClosureProperties k, ToricExtension.integralClosureInvariant k, ToricExtension.valuativePointProperties k, ToricExtension.normalizedBlowupProperties k, ToricExtension.normalizedBlowupCalculus k, ToricExtension.modelProperties k,
    ToricExtension.normalizedBlowupIsVariety k, ToricExtension.seminormSpaceCompactTubesClosed k, ToricExtension.toricExtensionGradingExists k, ToricExtension.toricExtensionDominatesUnique k, ToricExtension.toricExtensionIsVariety k, ToricExtension.toricExtensionPreservesIdeals k, ToricExtension.toricExtensionTubeEq k,
    ToricExtension.krullDomainProperty k, ToricExtension.toricExtensionBlowupComm k⟩

theorem boundaryContainsParameters_of_fact {k K : Type u} [CommRing k] [Field K] [Algebra k K] {j m : ℕ} {t : Fin m → k} (F : EquivariantBoundaryVariety k K j)
    [h : Fact (BoundaryContainsParameters F t)] : BoundaryContainsParameters F t :=
  h.out

instance instFactBoundaryContainsParametersFrameOverBase {k K K' : Type u} [CommRing k] [IsDomain k] [IsNoetherianRing k] [Field K] [Algebra k K]
    [FaithfulSMul k K] [Field K'] [Algebra k K'] [Algebra K K'] [IsScalarTower k K K'] {m : ℕ} {t : Fin m → k}
    (F₀ : EquivariantBoundaryVariety k K 0) [h : Fact (BoundaryContainsParameters F₀ t)] {l : ℕ} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K') : Fact (BoundaryContainsParameters X'.F t) :=
  ⟨BoundaryLocalToricForm.boundaryContainsParameters_frameOverBase (ToricExtension.chartAxioms k) F₀ h.out X'⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
