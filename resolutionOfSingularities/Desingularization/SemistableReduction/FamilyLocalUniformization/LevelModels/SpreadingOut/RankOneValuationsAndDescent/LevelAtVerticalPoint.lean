import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.TaylorStableIdeal
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.SpreadDataAway
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.SpreadOutAtLevel
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.IntegrallyClosedReducedFiber
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FormsDirected
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ExistsForm
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EssFiniteTypeOfFGFractionField
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FieldOfDefinitionSubfield
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem exists_level_at_verticalPoint : Desingularization.SemistableReduction.LevelSubrings.ExistsLevelAtVerticalPoint.{u} := by
  classical
  intro kk _ _ g K _ _ R πR hR hV C f
  obtain ⟨A, hA, p, hp, rfl⟩ := hR
  obtain ⟨L₀⟩ := Desingularization.SemistableReduction.LevelSubrings.existsForm kk g K (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.essFiniteTypeOfFGFractionField kk g K A hA.1 hA.2.1)
  obtain ⟨t, ht⟩ := hA.1
  obtain ⟨L, -, hL⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_ge_forall_mem_range_embedding Desingularization.SemistableReduction.LevelSubrings.formsDirected L₀
    (t ∪ {f} ∪ Finset.univ.image (fun i => (C.e i : K)) ∪ Finset.univ.image C.y ∪ Finset.univ.image C.W ∪
      Finset.univ.image (fun q : Fin C.m × Fin C.r => algebraMap g.Eb K (C.t q.1 q.2 : g.Eb)))
  have hLt : ∀ x ∈ t, ∃ y, L.incl y = x := fun x hx => hL x (by simp only [Finset.mem_union]; tauto)
  have hpre : ∀ x : K, ∃ y : L.formField, x ∈ t → L.incl y = x := by
    intro x
    by_cases hx : x ∈ t
    · obtain ⟨y, hy⟩ := hLt x hx
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose pre hpre using hpre
  have himg : L.incl '' ((t.image pre : Finset L.formField) : Set L.formField) = (t : Set K) := by
    rw [Finset.coe_image, Set.image_image]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      show L.incl (pre y) ∈ _
      rw [hpre y hy]
      exact hy
    · intro hx
      exact ⟨x, hx, hpre x hx⟩
  obtain ⟨c⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.nonempty_pointedAffineCurve Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsFGSubalgebraLocalizingToLevelRing L
  obtain ⟨hch, -, hc, -, hmod⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isAffineChart_modelChart_of_eq_adjoin L c hA (t.image pre) (by rw [himg, ht])
  refine ⟨L, hL f (by simp), (Desingularization.SemistableReduction.LevelSubrings.verticalLocalizationPointDefinedOver_of_linearDisjointSymm Desingularization.SemistableReduction.LevelSubrings.existsFreeBasisStartingWithOne Desingularization.SemistableReduction.LevelSubrings.linearDisjoint_symm kk g K L A p hp hch hV).1, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨_, hc, ?_⟩
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.comapSubalgebra_localizationAt_eq_localizationAt_comap L hch hp]
    exact hmod.localizationAt_mem_spec (L.isPrime_comap_comapSubalgebraHom hp)
  · intro i
    exact hL _ (by simp)
  · intro i
    exact hL _ (by simp)
  · intro i
    exact hL _ (by simp)
  · intro s i
    obtain ⟨y, hy⟩ := hL (algebraMap g.Eb K (C.t s i : g.Eb)) (by
      simp only [Finset.mem_union]
      exact Or.inr (Finset.mem_image.2 ⟨(s, i), Finset.mem_univ _, rfl⟩))
    exact L.mem_subfield_of_embedding_eq_algebraMap hy

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
