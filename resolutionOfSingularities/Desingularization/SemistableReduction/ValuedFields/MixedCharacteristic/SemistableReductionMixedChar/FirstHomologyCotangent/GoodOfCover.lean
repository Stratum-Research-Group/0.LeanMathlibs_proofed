import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.FirstHomologyCotangent.FirstHomologyCotangent
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.FirstHomologyCotangent.Composition
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.FirstHomologyCotangent.Cover
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.SimpleExtensions.Equivalence
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.SimpleExtensions.SimpleExtension
universe u

namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.CohomologicalFlatness

theorem good_of_cover : CohomologicallyFlatOfCover.{u} := by
  intro A B B' _ _ _ _ _ _ _ h
  refine ⟨flat_of_cover B B' fun S => ?_, Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.FormalSmoothness.subsingleton_firstCotangentHomology_of_cover B B' fun S => ?_,
    injective_of_cover A B B' fun S => ?_⟩
  · obtain ⟨R, hR, hG⟩ := h S
    exact ⟨R, hR, hG.flat⟩
  · obtain ⟨R, hR, hG⟩ := h S
    exact ⟨R, hR, hG.h1⟩
  · obtain ⟨R, hR, hG⟩ := h S
    exact ⟨R, hR, hG.inj⟩

theorem good_of_simple : CohomologicallyFlatOfIsSimple.{u} := cohomologicallyFlatOfIsSimple_of_cohomologicallyFlatOfCover good_of_cover

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.CohomologicalFlatness
