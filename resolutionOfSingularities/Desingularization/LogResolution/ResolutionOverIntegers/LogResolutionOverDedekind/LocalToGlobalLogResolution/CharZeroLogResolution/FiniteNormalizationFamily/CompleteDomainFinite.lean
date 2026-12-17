import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.CharZeroResolutionPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.CohenStructureTheorem
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompleteNoetherNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.PowerSeriesIntegrallyClosed
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis IsLocalRing

theorem completeDomainFiniteOverNormal : CompleteDomainFiniteOverNormal.{u} := by
  intro A _ _ _ hA hchar D _ _ _ hD
  obtain ⟨m, φ, hφ, -⟩ := HironakaCharZero.cohenStructureTheoremCharZero A hA hchar
  let ψ : MvPowerSeries (Fin m) (ResidueField A) →+* D := (algebraMap A D).comp φ
  have hψ : Function.Surjective ψ := hD.comp hφ
  have := CohenStructureAndGRings.NoetherNormalizationComplete.isAdicComplete_field (ResidueField A)
  obtain ⟨n, g, hg, hgf⟩ := CohenStructureAndGRings.NoetherNormalizationComplete.exists_injective_finite_of_hasContentFactorization (ResidueField A)
    (CohenStructureAndGRings.NoetherNormalizationComplete.hasContentFactorization_field _) m D ψ hψ (ψ.comp MvPowerSeries.C).injective
  have : IsDomain (MvPowerSeries (Fin n) (ResidueField A)) := NoZeroDivisors.to_isDomain _
  have : IsIntegrallyClosed (MvPowerSeries (Fin n) (ResidueField A)) :=
    CohenStructureAndGRings.mvPowerSeriesIntegrallyClosed _ n
  have hc : CharZero (MvPowerSeries (Fin n) (ResidueField A)) :=
    charZero_of_injective_ringHom (f := MvPowerSeries.C) MvPowerSeries.C_injective
  exact ⟨MvPowerSeries (Fin n) (ResidueField A), inferInstance, inferInstance, inferInstance,
    inferInstance, g.toAlgebra, hg, hgf, hc⟩

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
