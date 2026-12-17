import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FiniteSubfieldCorrespondence
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ExistsForm
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FormEqBaseChange
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.FiniteLevelDefs
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem rangeEmbedding_isFiniteSubfieldCorrespondence : Desingularization.SemistableReduction.LevelSubrings.RangeEmbeddingIsFiniteSubfieldCorrespondence.{u} := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.rangeEmbeddingIsFiniteSubfieldCorrespondence_of_existsForm Desingularization.SemistableReduction.LevelSubrings.existsForm

theorem moveOfLevelMapsToFiniteLevel_valuation {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.MoveOfLevelMapsToFiniteLevel g.vE := by
  intro K _ _ σ τ hτ f
  obtain ⟨L, hL⟩ := (Desingularization.SemistableReduction.LevelSubrings.mapsFieldOfDefinitionToPowerSeries_iff_exists_moveIsOfLevel Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.rangeEmbedding_isFiniteSubfieldCorrespondence g (⇑τ)).mp hτ
  obtain ⟨L', hLL, y', hy'⟩ := (Desingularization.SemistableReduction.LevelSubrings.formsDirected kk g K).2.1 L f
  refine (Desingularization.SemistableReduction.LevelSubrings.hasCoeffsInFieldOfDefinition_iff_exists_seriesIsOfLevel Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.rangeEmbedding_isFiniteSubfieldCorrespondence g (τ f)).mpr ⟨L', fun d => ?_⟩
  obtain ⟨n, c, h, hc, hrep⟩ := Desingularization.SemistableReduction.LevelSubrings.form_eq_baseChange_of_le kk g K L L' hLL y'
  rw [← hy', hrep, map_sum, map_sum]
  refine RingHom.mem_fieldRange.mp (sum_mem fun i _ => ?_)
  have h1 : τ (algebraMap g.Eb K (c i) * L.incl (h i)) =
      C (algebraMap g.Eb K (c i)) * τ (L.incl (h i)) := by
    rw [map_mul]
    congr 1
    rw [τ.commutes (c i), MvPowerSeries.algebraMap_apply]
  rw [h1, coeff_C_mul]
  obtain ⟨z, hz⟩ := L'.base (c i) (hc i)
  obtain ⟨t, ht⟩ := hL (h i) d
  exact mul_mem (RingHom.mem_fieldRange.mpr ⟨z, hz⟩)
    (hLL.2 (RingHom.mem_fieldRange.mpr ⟨t, ht⟩))

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
