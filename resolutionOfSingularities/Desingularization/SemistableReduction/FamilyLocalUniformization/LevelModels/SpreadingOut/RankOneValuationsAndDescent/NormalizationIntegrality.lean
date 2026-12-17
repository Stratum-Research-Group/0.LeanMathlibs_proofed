import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.NormalizationFiniteness
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem memNormalizeIffIsIntegral : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.MemNormalizeIffIsIntegral.{u} := by
  intro k _ vk K _ _ A x
  constructor
  · intro hx
    unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization at hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy => exact hy
    | algebraMap r =>
      have : algebraMap vk.integer K r = algebraMap A K (algebraMap vk.integer A r) := rfl
      rw [this]; exact isIntegral_algebraMap
    | add y z _ _ hy hz => exact hy.add hz
    | mul y z _ _ hy hz => exact hy.mul hz
  · intro hx
    exact Algebra.subset_adjoin hx

theorem vertexValuationLeOneOnLevelNormalization : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.VertexValuationLeOneOnLevelNormalization.{u} := by
  intro kk _ g K _ _ A L w hw y hy
  unfold Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.familyNormalizationOfLevelForm Desingularization.LogRegularModels.normalization at hy
  induction hy using Algebra.adjoin_induction with
  | mem z hz =>
    let φ : L.comapSubalgebra A →+* w.integer :=
      (L.incl.comp (L.comapSubalgebra A).val.toRingHom).codRestrict w.integer (fun x => hw.2.1 _ x.2)
    have h : (algebraMap w.integer K).comp φ = L.incl.comp (algebraMap (L.comapSubalgebra A) L.formField) :=
      RingHom.ext fun _ => rfl
    have hz' : IsIntegral w.integer (L.incl z) := IsIntegral.map_of_comp_eq φ L.incl h hz
    exact (Valuation.integer.integers w).mem_of_integral hz'
  | algebraMap c =>
    rw [L.compat, hw.1]; exact g.valuation_algebraMap_le_one c
  | add a b _ _ ha hb =>
    rw [map_add]; exact (w.map_add _ _).trans (max_le ha hb)
  | mul a b _ _ ha hb =>
    rw [map_mul, map_mul]; exact mul_le_one' ha hb

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
