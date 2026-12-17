import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.IdealSheaf.SeparatedModel
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.IdealSheaf.IdealSheafGenerators
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.IdealSheaf.ValuativeSeparatedness
import Desingularization.HironakaResolution.Schemes.IdealSheafData
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels
open Desingularization.SemistableReduction.SchemeModels Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u

namespace SectionsSubalgebra
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable {S : Scheme.{u}} [IsIntegral S] (M : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel S k K)

theorem stalkToField_injective (x : S) : Function.Injective (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.stalkToField M x) := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationSubringPoint.stalkToField_injective M x

theorem isUnitIn_stalkToField_iff (x : S) (s : S.presheaf.stalk x) : Desingularization.LogRegularModels.IsUnitIn (M.stalkSubalgebra x) (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.stalkToField M x s) ↔ IsUnit s := by
  constructor
  · rintro ⟨-, h0, hinv⟩
    obtain ⟨t, ht⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.mem_stalkSubalgebra_iff M).1 hinv
    have h : s * t = 1 := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.stalkToField_injective M x (by rw [map_mul, map_one, ht, mul_inv_cancel₀ h0])
    exact ⟨⟨s, t, h, by rw [mul_comm]; exact h⟩, rfl⟩
  · intro hs
    obtain ⟨t, hst⟩ := hs.exists_right_inv
    have h1 : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.stalkToField M x s * Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.stalkToField M x t = 1 := by rw [← map_mul, hst, map_one]
    refine ⟨(Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.mem_stalkSubalgebra_iff M).2 ⟨s, rfl⟩, left_ne_zero_of_mul_eq_one h1, ?_⟩
    rw [inv_eq_of_mul_eq_one_right h1]
    exact (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.mem_stalkSubalgebra_iff M).2 ⟨t, rfl⟩

end

section
variable {S S' : Scheme.{u}} [IsIntegral S] [IsIntegral S'] (M : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel S k K) (M' : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel S' k K)
  (f : S' ⟶ S)

theorem stalkToField_stalkMap (hC : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.Compatible M M' f) (x' : S') (a : S.presheaf.stalk (f.base x')) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.stalkToField M' x' ((f.stalkMap x').hom a) = Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.stalkToField M (f.base x') a := hC x' a

theorem dominates_of_compatible (hC : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.Compatible M M' f) (x' : S') : Desingularization.LogRegularModels.Dominates (M'.stalkSubalgebra x') (M.stalkSubalgebra (f.base x')) := by
  constructor
  · intro r hr
    obtain ⟨s, rfl⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.mem_stalkSubalgebra_iff M).1 hr
    exact (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.mem_stalkSubalgebra_iff M').2 ⟨_, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.stalkToField_stalkMap M M' f hC x' s⟩
  · rintro r ⟨hr, hnu⟩
    obtain ⟨s, rfl⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.mem_stalkSubalgebra_iff M).1 hr
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.isUnitIn_stalkToField_iff] at hnu
    rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.stalkToField_stalkMap M M' f hC x' s]
    refine ⟨(Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.mem_stalkSubalgebra_iff M').2 ⟨_, rfl⟩, ?_⟩
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.isUnitIn_stalkToField_iff]
    exact fun hu => hnu ((isUnit_map_iff (f.stalkMap x').hom s).1 hu)

end
end SectionsSubalgebra
end Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels
