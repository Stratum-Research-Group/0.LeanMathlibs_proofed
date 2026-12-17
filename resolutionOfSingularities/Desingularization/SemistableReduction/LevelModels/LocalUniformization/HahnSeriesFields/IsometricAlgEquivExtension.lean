import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamily
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GradedClassResidueField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GaussPointFamilies
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.BasePointStabilizer
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AlgebraicCoefficientClosure
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.TypeStabilizer
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ConnectedSubgroup
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ConnectedSubgroupCommutator
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.SolvableTorsionNilpotent
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AlgebraicMatroidGenericity
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.CharacterRelationsClosure
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.RationalRankResidueTrdeg
open Set IntermediateField

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedPoint

universe u

section
variable {k : Type u} [Field k]

theorem trdeg_sup_adjoin_le {Ω : Type u} [Field Ω] [Algebra k Ω] (L : IntermediateField k Ω)
    (s : Finset Ω) :
    Algebra.trdeg k (L ⊔ adjoin k (s : Set Ω) : IntermediateField k Ω) ≤
      Algebra.trdeg k L + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : L ⊔ adjoin k ((∅ : Finset Ω) : Set Ω) = L := by simp
    rw [e]; simp
  | insert a s ha ih =>
    have e : L ⊔ adjoin k ((insert a s : Finset Ω) : Set Ω) =
        (L ⊔ adjoin k (s : Set Ω)) ⊔ k⟮a⟯ := by
      rw [Finset.coe_insert, Set.insert_eq, adjoin_union, sup_comm (adjoin k {a}), ← sup_assoc]
    rw [e, Finset.card_insert_of_notMem ha]
    refine (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.RankTranscendenceBounds.trdeg_sup_adjoin_le _ a).trans ?_
    push_cast
    rw [← add_assoc]
    exact add_le_add ih le_rfl

end

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedPoint
