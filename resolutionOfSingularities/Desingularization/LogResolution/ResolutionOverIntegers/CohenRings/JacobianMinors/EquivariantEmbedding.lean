import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.SncStructureOfLogPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ResolutionHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem equivariantEmbeddingOfLogPrincipalization_of_finiteNormalization (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EquivariantEmbeddingOfLogPrincipalization Λ p κ red s t φ :=
  fun hI hE hB => existsSncStructureNearOfHyperplaneIdealWith_of_logPrincipalization Λ p κ red s t φ (hFN hB) hI hE hB
end

theorem equivariantEmbeddingOfLogPrincipalizationForAllBases (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (hFN : ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ) (t : Fin m → Λ)
      (φ : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EquivariantEmbeddingOfLogPrincipalizationForAllBases p κ :=
  fun Λ _ _ red e m s t φ => equivariantEmbeddingOfLogPrincipalization_of_finiteNormalization Λ p κ red s t φ (hFN Λ red e m s t φ)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
