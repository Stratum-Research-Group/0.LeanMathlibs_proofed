import Desingularization.SemistableReduction.LevelModels.CompleteValuedGrounds.ValuedGroundOfCompleteField
import Desingularization.SemistableReduction.LevelModels.CompleteValuedGrounds.AdicCompletionValuedField
import Desingularization.SemistableReduction.LevelModels.CompleteValuedGrounds.TranscendenceDegreeOne
noncomputable section

namespace Desingularization.SemistableReduction.LevelSubrings.LaurentSeriesValuedField

universe u

theorem existsValuedGroundOfDVR : Desingularization.SemistableReduction.LevelSubrings.ExistsValuedGroundOfDVR.{u} := by
  intro p _ k _ _ _ O _ _ _ _ hE hsurj
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  exact AdicCompletionValuedField.exists_valuedGround_of_completeValuedFieldWithParameter (AdicCompletionValuedField.adicCompletionValuedField O ϖ hϖ hsurj) ϖ hϖ (AdicCompletionValuedField.adicCompletionValuedField_parameter O ϖ hϖ hsurj)
    (AdicCompletionValuedField.adicCompletionValuedField_norm_embedding_le_one O ϖ hϖ hsurj) (AdicCompletionValuedField.adicCompletionValuedField_norm_embedding_lt_one_iff O ϖ hϖ hsurj) (AdicCompletionValuedField.adicCompletionValuedField_exists_algebraMap_eq O ϖ hϖ hsurj)
    (exists_finset_adjoin_eq_top_fractionRing hE) (isAlgebraic_adjoin_irreducible_fractionRing hE hsurj ϖ hϖ)

end Desingularization.SemistableReduction.LevelSubrings.LaurentSeriesValuedField

end
