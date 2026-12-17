import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ProjectiveChart
import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.UniqueFactorizationRegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.HomogeneousCoordinates
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ExistsClosedEmbeddingIntoAmbient end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ExistsClosedEmbeddingIntoAmbient

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension 
universe u

namespace ProjectiveSpaceCharts
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ExistsClosedEmbeddingIntoAmbient Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ProjectiveSpaceCharts
open MvPolynomial

variable (Λ : Type u) [CommRing Λ] [IsDomain Λ] (N : ℕ)

variable {Λ N}

variable [IsRegularLocalRing Λ]

instance (priority := low) _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ProjectiveSpaceCharts.instIsRegularRingOfIsRegularLocalRing : IsRegularRing Λ :=
  Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.FactorialityOfRegularLocalRings.AuslanderBuchsbaumFactoriality.isRegularRing_of_isRegularLocalRing Λ

instance (priority := low) _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ProjectiveSpaceCharts.instUniqueFactorizationMonoidOfIsRegularLocalRing : UniqueFactorizationMonoid Λ := (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.FactorialityOfRegularLocalRings.isDomain_and_uniqueFactorizationMonoid_of_isRegularLocalRing Λ).2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ProjectiveSpaceCharts.isChart_projChart (a : Fin (N + 1)) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (projectiveChart (k := Λ) (homogeneousCoordinates Λ N) a) := by
  classical
  refine ⟨⟨Finset.univ.image (fun i => homogeneousCoordinates Λ N i / homogeneousCoordinates Λ N a), by simp [projectiveChart]⟩, isFractionField_homogeneousCoordinates a, fun x hx => ?_⟩
  haveI : IsFractionRing (projectiveChart (k := Λ) (homogeneousCoordinates Λ N) a) (PolynomialFractionField Λ N) := IsFractionRing.of_field _ _ (fun z => by
    obtain ⟨p, hp, q, hq, -, rfl⟩ := isFractionField_homogeneousCoordinates a z
    exact ⟨⟨p, hp⟩, ⟨q, hq⟩, rfl⟩)
  haveI : IsIntegrallyClosed (projectiveChart (k := Λ) (homogeneousCoordinates Λ N) a) := IsIntegrallyClosed.of_equiv (chartEquivMvPolynomial a).toRingEquiv
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff).1 hx
  exact y.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ProjectiveSpaceCharts.isRegularLocalRing_of_mem_spec_projChart {a : Fin (N + 1)} {R : Subalgebra Λ (PolynomialFractionField Λ N)} (hR : R ∈ spec (projectiveChart (k := Λ) (homogeneousCoordinates Λ N) a)) :
    IsRegularLocalRing R := by
  have hB := chartAxioms_of_isNoetherianRing Λ
  have hle : projectiveChart (k := Λ) (homogeneousCoordinates Λ N) a ≤ R := ((hB.spec_iff).1 hR).2.1
  obtain ⟨p, hp, -, -, hloc⟩ := hB.atPrime hle hR
  letI : Algebra (projectiveChart (k := Λ) (homogeneousCoordinates Λ N) a) R := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI : IsLocalization.AtPrime R p := hloc
  have hr : IsRegularRing (projectiveChart (k := Λ) (homogeneousCoordinates Λ N) a) := IsRegularRing.of_ringEquiv (chartEquivMvPolynomial a).toRingEquiv
  have hl : IsRegularLocalRing (Localization.AtPrime p) := hr.isRegularLocalRing_localization p
  exact IsRegularLocalRing.of_ringEquiv (R := Localization.AtPrime p)
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) R).toRingEquiv

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ProjectiveSpaceCharts.isNormalVariety_projectiveClosure : IsNormalVariety (projectiveClosure (k := Λ) (homogeneousCoordinates Λ N)) := by
  have hB := chartAxioms_of_isNoetherianRing Λ
  refine ⟨⟨Set.range (projectiveChart (k := Λ) (homogeneousCoordinates Λ N)), Set.finite_range _, Set.range_nonempty _, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ProjectiveSpaceCharts.isChart_projChart a
  · simp only [projectiveClosure, Set.biUnion_range]
  · intro R hR R' hR' O hO h1 h2
    exact eq_of_dominates_of_mem_projectiveClosure hB homogeneousCoordinates_ne_zero hR hR' hO h1 h2

end ProjectiveSpaceCharts
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
