import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.AlgebraicIndependentTail
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section

open scoped BigOperators
open IntermediateField
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsRatFuncLiftOfFirstVar
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem existsRatFuncLiftOfFirstVar : (ExistsRatFuncLiftOfFirstVar (k := k)) := by
  intro K K' _ _ _ _ i s v hV
  have hu : Transcendental i.fieldRange (v 0) := hV.1.transcendental 0
  refine ⟨ratFuncLift i (v 0) hu, ratFuncLift_algebraMap i (v 0) hu, ratFuncLift_X i (v 0) hu, ?_, ?_⟩
  · refine algebraicIndependent_of_subset_base (IntermediateField.adjoin i.fieldRange (v '' {0})) _ ?_ _ (algebraicIndependent_tail_intermediateFieldAdjoin_head v hV.1)
    intro y hy
    obtain ⟨g, rfl⟩ := AlgHom.mem_fieldRange.1 hy
    refine ratFuncLift_mem i (v 0) hu (IntermediateField.adjoin i.fieldRange (v '' {0})).toSubfield (fun f => ?_) ?_ g
    · exact IntermediateField.algebraMap_mem _ (⟨i f, AlgHom.mem_fieldRange.2 ⟨f, rfl⟩⟩ : i.fieldRange)
    · exact IntermediateField.subset_adjoin _ _ ⟨0, rfl, rfl⟩
  · rw [eq_top_iff, ← hV.2, IntermediateField.adjoin_le_iff]
    rintro y (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨algebraMap K (RatFunc K) f, ratFuncLift_algebraMap i (v 0) hu f⟩)
    · induction a using Fin.cases with
      | zero => exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨RatFunc.X, ratFuncLift_X i (v 0) hu⟩)
      | succ b => exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨b, rfl⟩)

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
