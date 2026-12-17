import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.SeparatedModel
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.IdealSheafOfGenerators
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.ValuationRingDomination
import Desingularization.HironakaResolution.Schemes.IdealSheafData
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.BlowupModels
open Desingularization.SemistableReduction.SchemeModels Desingularization.RegularLocalRings Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u

namespace SectionsImage
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

section
variable {S : Scheme.{u}} [IsIntegral S] (M : SeparatedModel S vk K)

theorem stalkToField_injective (x : S) : Function.Injective (stalkToField M x) := Desingularization.SemistableReduction.BlowupModels.ValuationSubringPoint.stalkToField_injective M x

theorem isUnitIn_stalkToField_iff (x : S) (s : S.presheaf.stalk x) : IsUnitIn (M.stalkSubalgebra x) (stalkToField M x s) ↔ IsUnit s := by
  constructor
  · rintro ⟨-, h0, hinv⟩
    obtain ⟨t, ht⟩ := (mem_stalkSubalgebra_iff M).1 hinv
    have h : s * t = 1 := stalkToField_injective M x (by rw [map_mul, map_one, ht, mul_inv_cancel₀ h0])
    exact ⟨⟨s, t, h, by rw [mul_comm]; exact h⟩, rfl⟩
  · intro hs
    obtain ⟨t, hst⟩ := hs.exists_right_inv
    have h1 : stalkToField M x s * stalkToField M x t = 1 := by rw [← map_mul, hst, map_one]
    refine ⟨(mem_stalkSubalgebra_iff M).2 ⟨s, rfl⟩, left_ne_zero_of_mul_eq_one h1, ?_⟩
    rw [inv_eq_of_mul_eq_one_right h1]
    exact (mem_stalkSubalgebra_iff M).2 ⟨t, rfl⟩

end

section
variable {S S' : Scheme.{u}} [IsIntegral S] [IsIntegral S'] (M : SeparatedModel S vk K) (M' : SeparatedModel S' vk K)
  (f : S' ⟶ S)

theorem stalkToField_stalkMap (hC : IsCompatible M M' f) (x' : S') (a : S.presheaf.stalk (f.base x')) :
    stalkToField M' x' ((f.stalkMap x').hom a) = stalkToField M (f.base x') a := hC x' a

theorem dominates_of_isCompatible (hC : IsCompatible M M' f) (x' : S') : Dominates (M'.stalkSubalgebra x') (M.stalkSubalgebra (f.base x')) := by
  constructor
  · intro r hr
    obtain ⟨s, rfl⟩ := (mem_stalkSubalgebra_iff M).1 hr
    exact (mem_stalkSubalgebra_iff M').2 ⟨_, stalkToField_stalkMap M M' f hC x' s⟩
  · rintro r ⟨hr, hnu⟩
    obtain ⟨s, rfl⟩ := (mem_stalkSubalgebra_iff M).1 hr
    rw [isUnitIn_stalkToField_iff] at hnu
    rw [← stalkToField_stalkMap M M' f hC x' s]
    refine ⟨(mem_stalkSubalgebra_iff M').2 ⟨_, rfl⟩, ?_⟩
    rw [isUnitIn_stalkToField_iff]
    exact fun hu => hnu ((isUnit_map_iff (f.stalkMap x').hom s).1 hu)

end
end SectionsImage
end Desingularization.SemistableReduction.BlowupModels
