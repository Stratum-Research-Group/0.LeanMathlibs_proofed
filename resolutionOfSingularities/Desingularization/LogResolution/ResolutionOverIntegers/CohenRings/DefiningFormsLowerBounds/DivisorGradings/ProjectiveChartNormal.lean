import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.ProjectiveChartCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.UniqueFactorizationRegularLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ProjectiveClosure
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ExistsClosedEmbeddingIntoAmbient
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (IsOpenInProjectiveSpaceWith projectiveChart)
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ProjectiveClosure (isFractionField_projectiveChart chartEquivMvPolynomial)
universe u

variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {sb : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
  {KY : Type u} [Field KY] [Algebra Λ KY] [FaithfulSMul Λ KY] {N : ℕ}

theorem isNormalAffineChart_projectiveChart (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red sb t φ) {FY : EquivariantBoundaryVariety Λ KY 0} {s : Fin (N + 1) → KY}
    (h : IsOpenInProjectiveSpaceWith FY N s) (a : Fin (N + 1)) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (projectiveChart (k := Λ) s a) := by
  classical
  haveI : IsDomain Λ := hB.isDomain
  haveI : IsRegularLocalRing Λ := hB.isRegularLocalRing
  haveI : UniqueFactorizationMonoid Λ := (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.FactorialityOfRegularLocalRings.isDomain_and_uniqueFactorizationMonoid_of_isRegularLocalRing Λ).2
  refine ⟨⟨Finset.univ.image (fun i => s i / s a), by simp [projectiveChart]⟩, isFractionField_projectiveChart h a, fun x hx => ?_⟩
  haveI : IsFractionRing (projectiveChart (k := Λ) s a) KY := IsFractionRing.of_field _ _ (fun z => by
    obtain ⟨u0, hu0, v0, hv0, -, rfl⟩ := isFractionField_projectiveChart h a z
    exact ⟨⟨u0, hu0⟩, ⟨v0, hv0⟩, rfl⟩)
  haveI : IsIntegrallyClosed (projectiveChart (k := Λ) s a) :=
    IsIntegrallyClosed.of_equiv (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ProjectiveClosure.chartEquivMvPolynomial h a).toRingEquiv
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff).1 hx
  exact y.2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ProjectiveClosure
