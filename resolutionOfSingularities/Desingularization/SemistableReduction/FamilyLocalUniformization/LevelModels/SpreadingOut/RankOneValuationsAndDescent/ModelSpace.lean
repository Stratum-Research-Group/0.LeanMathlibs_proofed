import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LocalizationPoint
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.VerticalLocalization
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem modelSpaceIsVariety : Desingularization.SemistableReduction.LevelSubrings.ModelSpaceIsVariety.{u} := by
  intro kk _ _ g K _ _ L X d
  refine ⟨⟨d.m '' d.s, d.fin.image _, d.ne.image _, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact d.mch A hA
  · show (⋃ A ∈ d.s, Desingularization.LogRegularModels.spec (d.m A)) = _
    rw [Set.biUnion_image]
  · intro R hR R' hR' O hO h1 h2
    obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
    obtain ⟨B, hB, hRB⟩ := Set.mem_iUnion₂.1 hR'
    exact d.sep A hA B hB R hRA R' hRB O hO h1 h2

theorem uniformizerMemModelSpacePoints : Desingularization.SemistableReduction.LevelSubrings.UniformizerMemModelSpacePoints.{u} := by
  intro kk _ _ g K _ _ L X d S hS
  obtain ⟨A, hA, hSA⟩ := Set.mem_iUnion₂.1 hS
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_of_mem_spec_subfield hSA (d.mO A hA d.c.pis)

theorem levelFormsMemModelSpace : Desingularization.SemistableReduction.LevelSubrings.LevelFormsMemModelSpace.{u} := by
  intro kk _ _ g K _ _ L X d R hR
  rw [d.cov] at hR
  obtain ⟨A, hA, p, hp, rfl⟩ := Set.mem_iUnion₂.1 hR
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.comapSubalgebra_localizationAt_eq_localizationAt_comap L (d.ch A hA).2 hp]
  exact Set.mem_iUnion₂.2 ⟨A, hA, (d.mod A hA).localizationAt_mem_spec (hp.comap _)⟩

theorem verticalPointsHaveLevel : Desingularization.SemistableReduction.LevelSubrings.VerticalPointsHaveLevel.{u} := by
  intro kk _ _ g K _ _ L X d R hR hV
  rw [d.cov] at hR
  obtain ⟨A, hA, p, hp, rfl⟩ := Set.mem_iUnion₂.1 hR
  exact (Desingularization.SemistableReduction.LevelSubrings.verticalLocalizationPointDefinedOver_of_linearDisjointSymm Desingularization.SemistableReduction.LevelSubrings.existsFreeBasisStartingWithOne Desingularization.SemistableReduction.LevelSubrings.linearDisjoint_symm kk g K L A p hp (d.ch A hA).2 hV).1

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
