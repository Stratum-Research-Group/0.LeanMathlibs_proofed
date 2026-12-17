import LargeCharacteristic.Excellent.Principalisation
import LargeCharacteristic.Excellent.StageInvariantExists
import LargeCharacteristic.Excellent.BaseField
import LargeCharacteristic.Excellent.FieldExcellent

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

namespace LargeCharacteristic

namespace Excellent

theorem principalisationExcellentLargeCharacteristic :
    PrincipalisationExcellentLargeCharacteristic.{u} := by
  intro d
  obtain ⟨p₀, hp₀⟩ := exists_excStageInvariant.{u} d
  refine ⟨p₀, fun p hp hle => ?_⟩
  intro _ X hX hpX I hI
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨SI⟩ := hp₀ p hp hle (ULift.{u} (ZMod p))
  obtain ⟨f⟩ := baseField_exists_hom hpX
  exact principalisation_of_excStageInvariant SI (excellentFiniteTypeStable_of_charP (p := p) _) f hX
    I hI

theorem resolutionExcellentLargeCharacteristic : ResolutionExcellentLargeCharacteristic.{u} :=
  resolutionExcellentLargeCharacteristic_of_principalisation principalisationExcellentLargeCharacteristic

theorem resolutionAllFieldsLargeCharacteristic_of_excellentSchemes :
    ResolutionAllFieldsLargeCharacteristic.{u} :=
  resolutionAllFieldsLargeCharacteristic_of_excellent resolutionExcellentLargeCharacteristic
    fun p _ hp _ _ _ _ f hf => by
      have : Fact p.Prime := ⟨hp⟩
      have : LocallyOfFiniteType f := hf.2.2.1
      exact isExcellentScheme_of_locallyOfFiniteType (p := p) f

end Excellent

end LargeCharacteristic

end
