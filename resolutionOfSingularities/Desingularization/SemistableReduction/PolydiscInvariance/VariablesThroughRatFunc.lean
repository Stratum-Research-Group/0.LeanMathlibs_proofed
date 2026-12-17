import Desingularization.SemistableReduction.PolydiscInvariance.AlgebraicIndependenceAdjoin
open scoped BigOperators
open IntermediateField
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations.VarsFactorThroughRatFunc
universe u
variable (k : Type u) [Field k]

theorem varsFactorThroughRatFunc : VarsFactorThroughRatFunc k := by
  intro K K' _ _ _ _ i s v hV
  have hu : Transcendental i.fieldRange (v 0) := hV.1.transcendental 0
  refine ⟨liftRatFunc i (v 0) hu, liftRatFunc_algebraMap i (v 0) hu, liftRatFunc_X i (v 0) hu, ?_, ?_⟩
  · refine algebraicIndependent_of_le_intermediateField (IntermediateField.adjoin i.fieldRange (v '' {0})) _ ?_ _
      (algebraicIndependent_tail_intermediateFieldAdjoin_head v hV.1)
    intro y hy
    obtain ⟨g, rfl⟩ := AlgHom.mem_fieldRange.1 hy
    refine liftRatFunc_mem i (v 0) hu
      (IntermediateField.adjoin i.fieldRange (v '' {0})).toSubfield (fun f => ?_) ?_ g
    · exact IntermediateField.algebraMap_mem _
        (⟨i f, AlgHom.mem_fieldRange.2 ⟨f, rfl⟩⟩ : i.fieldRange)
    · exact IntermediateField.subset_adjoin _ _ ⟨0, rfl, rfl⟩
  · rw [eq_top_iff, ← hV.2, IntermediateField.adjoin_le_iff]
    rintro y (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _
        (Or.inl ⟨algebraMap K (RatFunc K) f, liftRatFunc_algebraMap i (v 0) hu f⟩)
    · induction a using Fin.cases with
      | zero =>
        exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨RatFunc.X, liftRatFunc_X i (v 0) hu⟩)
      | succ b => exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨b, rfl⟩)

end Desingularization.SemistableReduction.CubeTranslations
