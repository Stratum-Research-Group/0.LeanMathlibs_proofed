import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.MixedCharResolutionPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.PowerSeriesEmbeddedResolution
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.CohenFiniteness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.QuasiProjectiveFiniteComposition
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.GlobalSectionsMap

theorem existsLogResolutionPowerSeries_of_dominant (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ]
    (h : ∀ d, ExistsLogResolutionDominantPowerSeries p κ d) (m : ℕ) : ExistsLogResolutionPowerSeries p κ m := by
  intro O _ _ _ hO X f hXi hXn hp hqp Z hZ hreg n D hD hsnc l I hI
  have hq := ker_globalSectionsHom_isPrime hXi f
  have hpq : (p : MvPowerSeries (Fin m) O) ∉ RingHom.ker (globalSectionsHom f) := by
    rw [RingHom.mem_ker, globalSectionsHom_natCast]
    exact hp
  obtain ⟨d, ψ, hloc, hinj, hfin⟩ := cohenFinite_mixedCharacteristic p κ O hO m _ hq hpq
  have hqp' := quasiProjectiveCompFinite _ _ ψ _ hfin X f hqp (fun a ha => ha)
  exact h d O hO X (f ≫ Spec.map (CommRingCat.ofHom ψ)) hXi hXn hp (injective_appTop_comp_specMap f ψ hinj) hqp' Z
    (fun x hx => comp_specMap_base_closedPoint f ψ x (hZ x hx)) hreg n D hD hsnc l I hI

theorem logResolutionReductionToDominant (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] : LogResolutionReductionToDominant.{u} p κ :=
  fun h m => existsLogResolutionPowerSeries_of_dominant p κ h m

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic
