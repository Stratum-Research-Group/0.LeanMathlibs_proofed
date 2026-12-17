import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.BoundaryContainsParameters
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.NormalizedBlowupSnc
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.ProjectiveReembedding.PowDivisibleLocus
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem existsSncStructureNearOfHyperplaneIdeal_of_normalizedBlowup (hF : ExistsBoundaryContainsParametersVariety Λ p κ red s t φ) (hBl : NormalizedBlowupIsStrictNormalCrossings Λ p κ red s t φ)
    (hA : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.HasStructureNearPointsWithIdealNormPos Λ p κ red s t φ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ExistsSncStructureNearOfHyperplaneIdeal Λ p κ red s t φ := by
  intro hB KY _ _ _ FY hFp _hAmb nn hOne w hw hne
  obtain ⟨FN, hX, hπ⟩ := hF hB KY FY nn hFp hOne
  have hsub := hOne.2.2.1
  have hQP : IsQuasiProjective FY.X := by
    obtain ⟨-, -, -, N, y, -, hs0, hO, -⟩ := hOne
    exact ⟨N, y, hs0, hO⟩
  have hbl := hBl hB KY FY nn hOne
  subst hπ
  have h0 : 0 ≤ idealNorm FY.X FN.π w := by
    unfold idealNorm
    exact Real.sSup_nonneg (by rintro t ⟨R', -, -, f, -, rfl⟩; exact w.nonneg f)
  exact hA hB KY FY FN hQP hFp hX hsub hbl w hw (lt_of_le_of_ne h0 (Ne.symm hne))

theorem existsSncStructureNearOfHyperplaneIdeal_of_idealSheafProperties (hId : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties Λ) (hN : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties Λ) (hI : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.{u} Λ)
    (hA : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.HasStructureNearPointsWithIdealNormPos Λ p κ red s t φ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ExistsSncStructureNearOfHyperplaneIdeal Λ p κ red s t φ :=
  existsSncStructureNearOfHyperplaneIdeal_of_normalizedBlowup Λ p κ red s t φ (existsBoundaryContainsParametersVariety Λ p κ red s t φ) (normalizedBlowupIsStrictNormalCrossings_of_sncPrincipalIffRegularMonomial Λ p κ red s t φ hId hN hI) hA
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
