import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BaseGermConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.GoodPerfectValuationExistence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def ExistsCubeTower : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K), IsAdmissibleBase Λ p t B → Nonempty (CubeTower B.F)

def JoinDominatesOfJoinAtOrigin : Prop :=
  FrobeniusLiftBase Λ p κ red s t φ → ExistsCubeTower Λ p t → BaseGermConditions Λ p κ red s t φ → GoodPerfectValuationExistsOfAdmissible Λ p κ red s t φ →
    BaseGermJoinsAtLevelZero Λ p κ red s t φ → NormSphereGermHasJoinAtBase Λ p κ red s t φ
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
