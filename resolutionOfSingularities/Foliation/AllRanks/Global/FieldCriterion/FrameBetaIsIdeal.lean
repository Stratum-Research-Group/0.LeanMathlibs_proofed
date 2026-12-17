import Foliation.AllRanks.Global.JoinOfModels.GluingOfListedPiecesOfFrame
import Foliation.AllRanks.Global.FieldCriterion.ListResolutionEmptyExtraList

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification LocalGoodness Classical

theorem frameReducedIdealIsIdeal_holds : JoinOfModels.FrameReducedIdealIsIdeal.{u} := by
  intro k E _ _ _ K F X π hS ff
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := Curves.GlobalStep.perfectBaseField_of_charZero k
  have hUo : IsOpenSubspace ({R | R ∈ ff.model ∧ ¬ R ≤ ff.ξ} ∪ ff.Vξ) ff.model := by
    refine ⟨Set.union_subset (fun R hR => hR.1) ff.isOpenIn_adaptedNbhd.1, ?_⟩
    rintro R (hR | hR)
    · by_cases hξ : ff.ξ = ⊤
      · exact absurd (by rw [hξ]; exact le_top) hR.2
      · obtain ⟨A, hA, hRA, hAsub⟩ := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k).closure ff.isNormalVariety ff.hξ hξ).2.2 R hR
        exact ⟨A, hA, hRA, hAsub.trans Set.subset_union_left⟩
    · obtain ⟨A, hA, hRA, hAsub⟩ := ff.isOpenIn_adaptedNbhd.2 R hR
      exact ⟨A, hA, hRA, hAsub.trans Set.subset_union_right⟩
  have hUne : ({R | R ∈ ff.model ∧ ¬ R ≤ ff.ξ} ∪ ff.Vξ).Nonempty := ⟨ff.ξ, Or.inr ff.mem_adaptedNbhd⟩
  have hc := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k).compl ff.isNormalVariety hUo hUne).1
  have heq : ff.β = fun R => {f | f ∈ R ∧ ∀ R' ∈ ff.model, R ≤ R' →
      R' ∉ ({R | R ∈ ff.model ∧ ¬ R ≤ ff.ξ} ∪ ff.Vξ) → f ∈ nonUnits R'} := by
    funext R
    ext f
    simp only [FrameData.β, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hfR, hf⟩
      refine ⟨hfR, fun R' hR'W hle hnU => hf R' hR'W hle ?_ ?_⟩
      · by_contra h
        exact hnU (Or.inl ⟨hR'W, h⟩)
      · intro h
        exact hnU (Or.inr h)
    · rintro ⟨hfR, hf⟩
      refine ⟨hfR, fun R' hR'W hle hξ hnV => hf R' hR'W hle ?_⟩
      rintro (h | h)
      · exact h.2 hξ
      · exact hnV h
  rw [heq]
  exact hc

end Foliation.AllRanks.Global.FieldCriterion
