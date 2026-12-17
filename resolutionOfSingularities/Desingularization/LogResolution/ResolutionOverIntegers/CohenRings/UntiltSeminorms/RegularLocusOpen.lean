import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.ExcellenceHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RegularLocusOpen
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.OpenRegularLocus
universe u

theorem isOpen_regularLocus_of_regularLocusOpen {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ]
    [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (_hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hJ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.RegularLocusOpen Λ)
    (D : Type u) [CommRing D] [Algebra Λ D] [Algebra.FiniteType Λ D] :
    IsOpen {P : PrimeSpectrum D | IsRegularLocalRing (Localization.AtPrime P.asIdeal)} :=
  hJ D

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.OpenRegularLocus
