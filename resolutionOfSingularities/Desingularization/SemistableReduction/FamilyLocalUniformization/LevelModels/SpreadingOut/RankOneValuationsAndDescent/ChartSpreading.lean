import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ModelChartOverCurve
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.IntegrallyClosedReducedFiber
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.DefinedOverMonotone
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ExistsForm
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FormsDirected
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EssFiniteTypeOfFGFractionField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_fg_isLocalizationAtUnits_of_isChartDefinedOver (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (c : L.PointedAffineCurve) (A : Subalgebra g.vE.integer K) (hA : A.FG) (hF : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FractionFieldEq A) (hch : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A) :
    ∃ chart : Subalgebra kk L.formField, chart.FG ∧ Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField chart ∧ c.Oc ≤ chart ∧ Desingularization.SemistableReduction.LevelSubrings.IsLocalizationAtUnits L (L.comapSubalgebra A) chart := by
  obtain ⟨s, hs⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_finset_eq_adjoin_image_embedding L A hA hch
  have hl1 : L.comapSubalgebra A = Algebra.adjoin kk (L.subfieldIntegers ∪ (s : Set L.formField)) := by
    conv_lhs => rw [hs]
    exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.adjoin_finset_chart_definedOver kk g K L s).2
  set chart : Subalgebra kk L.formField := c.Oc ⊔ Algebra.adjoin kk (s : Set L.formField) with hA0
  have hO := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.subfieldIntegers_subset_comapSubalgebra_of_subalgebra L A
  have hA0le : chart ≤ L.comapSubalgebra A := by
    refine sup_le (fun x hx => hO (c.le hx)) ?_
    rw [hl1]; exact Algebra.adjoin_mono Set.subset_union_right
  have hfg : chart.FG := c.fg.sup ⟨s, rfl⟩
  have hfrac : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField chart := by
    intro x
    obtain ⟨α, hα, β, hβ, hβ0, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_eq_div_comapSubalgebra L hch hF x
    rw [hl1] at hα hβ
    obtain ⟨a, ha, u, hu, hu0, _, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_eq_div_coordinateRing_of_mem_adjoin L c _ hα
    obtain ⟨b, hb, w, hw, hw0, _, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_eq_div_coordinateRing_of_mem_adjoin L c _ hβ
    have hb0 : b ≠ 0 := by rintro rfl; simp at hβ0
    refine ⟨a * w, mul_mem ha (le_sup_left (a := c.Oc) hw), b * u, mul_mem hb (le_sup_left (a := c.Oc) hu), mul_ne_zero hb0 hu0, ?_⟩
    field_simp
  refine ⟨chart, hfg, hfrac, le_sup_left, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · rw [hl1] at hx
    obtain ⟨a, ha, u, hu, _, hui, hxa⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_eq_div_coordinateRing_of_mem_adjoin L c _ hx
    exact ⟨a, ha, u, le_sup_left (a := c.Oc) hu, c.le hu, hui, hxa⟩
  · rintro ⟨a, ha, u, _, _, hui, rfl⟩
    rw [div_eq_mul_inv]
    exact mul_mem (hA0le ha) (hO hui)

theorem forAllLargeForms_isChartDefinedOver_of_fg (A : Subalgebra g.vE.integer K) (hA : A.FG) (hF : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FractionFieldEq A) : Desingularization.SemistableReduction.LevelSubrings.ForAllLargeForms fun L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K => Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A := by
  obtain ⟨L₀⟩ := Desingularization.SemistableReduction.LevelSubrings.existsForm kk g K (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.essFiniteTypeOfFGFractionField kk g K A hA hF)
  obtain ⟨L, _, hL, _⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_ge_isChartDefinedOver_and_mem_range Desingularization.SemistableReduction.LevelSubrings.formsDirected L₀ A hA 0
  exact ⟨L, fun L' h => (Desingularization.SemistableReduction.LevelSubrings.definedOver_mono kk g K L L' h).1 A hL⟩
end

theorem eventuallyLevelFormIsLocalizationOfFG_of_existsFGSubalgebra (hC : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsFGSubalgebraLocalizingToLevelRing.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyLevelFormIsLocalizationOfFG.{u} := by
  intro kk _ _ g K _ _ A hA hF
  obtain ⟨L₀, h0⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.forAllLargeForms_isChartDefinedOver_of_fg A hA hF
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨c⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.nonempty_pointedAffineCurve hC L
  obtain ⟨chart, hfg, hfr, _, hmod⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_fg_isLocalizationAtUnits_of_isChartDefinedOver L c A hA hF (h0 L hL)
  exact ⟨chart, hfg, hfr, hmod⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
