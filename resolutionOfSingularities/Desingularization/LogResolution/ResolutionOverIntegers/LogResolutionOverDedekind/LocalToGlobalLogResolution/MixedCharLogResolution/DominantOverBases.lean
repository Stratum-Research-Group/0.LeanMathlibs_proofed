import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.MixedCharResolutionPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.PBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBasePowerSeries
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

theorem existsLogResolutionDominantPowerSeries_of_overBases (h : ExistsLogResolutionDominantOverBases.{u}) :
    ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p],
      IsFrobeniusFinite p κ → ∀ m, ExistsLogResolutionDominantPowerSeries.{u} p κ m := by
  intro p _ κ _ _ hF m O _ _ _ hO
  obtain ⟨e, sb, hsb⟩ := CohenStructureAndGRings.CohenStructureTheorem.existsFinitePBasis p κ hF
  obtain ⟨_, red, s, φ, -, hB⟩ := existsFrobeniusLiftBasePowerSeries p κ e sb hsb O hO m
  exact h ⟨p, O, κ, hO, m, red, e, s, φ, hB, hF⟩

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic
