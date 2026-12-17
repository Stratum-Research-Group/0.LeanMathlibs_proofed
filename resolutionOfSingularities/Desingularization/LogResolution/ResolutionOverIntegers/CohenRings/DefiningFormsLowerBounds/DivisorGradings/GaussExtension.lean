import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BoundaryVarietyDefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DescentLevels
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (IsOpenInProjectiveSpaceWith PointOverResidue formIdeal normalizedClosure pullbackAlong)
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (IsRadiusTorsorFrame RadiusTorsorHypotheses weightIdealProduct torusQuotient)
universe u

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def TorsorIdealIsAdmissible : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K']
  [Algebra Λ K'] [FaithfulSMul Λ K'] [Algebra K K'] [IsScalarTower Λ K K'] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j)
  (W V' : PointSpace Λ K) (Nn Dd : IdealSheaf Λ K) (r : ℕ) (T : K') (F' : EquivariantBoundaryVariety Λ K' (j + 1)) (Wp Vp : PointSpace Λ K'),
  F.IsBlowupModel W → IsOpenSubspace V' W → V'.Nonempty → F.G.IsCoveredByHomogeneousCharts V' → 0 < r → RadiusTorsorHypotheses F V' Nn Dd →
  IsRadiusTorsorFrame F V' Nn Dd r T F' → F'.IsBlowupModel Wp → IsOpenSubspace Vp Wp → Vp.Nonempty → F'.G.IsCoveredByHomogeneousCharts Vp →
  (∀ R ∈ Vp, IsStrictNormalCrossingsPrincipal (pullback F'.X F'.π) R) →
  F'.IsAdmissibleIdeal Vp (weightIdealProduct F'.G r)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DescentLevels
