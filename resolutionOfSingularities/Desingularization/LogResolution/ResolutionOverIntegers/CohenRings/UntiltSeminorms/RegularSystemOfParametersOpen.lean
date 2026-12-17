import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.RegularLocusOpen
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorBase.RegularSystemOfParametersOpen
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NonUnitsSpan
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.IntLocalizationAtPrime
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
universe u

theorem regularSystemOfParametersOpen_of_regularLocusOpen {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ]
    [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hJ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.RegularLocusOpen Λ) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RegularSystemOfParametersOpen Λ := by
  haveI : IsNoetherianRing Λ := hB.noeth
  exact Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.RegularParameterOpenness.regularSystemOfParametersOpen_of_regularLocusIsOpen Λ (fun D _ _ _ => OpenRegularLocus.isOpen_regularLocus_of_regularLocusOpen hB hJ D)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
