import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.RegularLocusOpenness
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
universe u

theorem hasOpenRegularLocusOfFiniteType_of_frobeniusLiftBase {p : ℕ} [Fact p.Prime] {Λ κ : Type u} [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p] {red : Λ →+* κ}
    {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : FrobeniusLiftBase Λ p κ red s t φ) : CohenStructureAndGRings.HasOpenRegularLocusOfFiniteType Λ :=
  FlatnessAndRegularity.regularLocusOpenOfBase p Λ κ red e m s t φ hB

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
