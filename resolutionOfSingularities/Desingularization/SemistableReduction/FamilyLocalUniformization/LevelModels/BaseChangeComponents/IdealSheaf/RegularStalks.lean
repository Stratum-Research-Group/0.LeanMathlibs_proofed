import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.IdealSheaf.SeparatedModel
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelProperties
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels
open Desingularization.SemistableReduction.SchemeModels Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u

namespace StalkFunctionField

section
variable {S : Scheme.{u}} [IsIntegral S]

theorem stalkToFunctionField_injective (x : S) : Function.Injective (Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField x).hom := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨U, hxU, a, rfl⟩ := S.presheaf.exists_germ_eq t
  have hg : ((S.presheaf.germ U x hxU) ≫ Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField x).hom a = 0 := by
    simpa using ht
  rw [Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField, TopCat.Presheaf.germ_stalkSpecializes] at hg
  have ha : a = 0 := germ_injective_of_isIntegral S (genericPoint S) _ (hg.trans (map_zero _).symm)
  simp [ha]

theorem stalkToFunctionField_germ (x : S) (U : S.Opens) (hx : x ∈ U) (a : Γ(S, U)) :
    (Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField x).hom ((S.presheaf.germ U x hx).hom a) =
      (S.presheaf.germ U (genericPoint S) (((genericPoint_spec S).mem_open_set_iff U.isOpen).mpr
        ⟨x, trivial, hx⟩)).hom a := by
  rw [Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField, ← ConcreteCategory.comp_apply, TopCat.Presheaf.germ_stalkSpecializes]
end

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel S k K)

noncomputable def stalkToField (x : S) : S.presheaf.stalk x →+* K := M.φ.comp (Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField x).hom

theorem stalkToField_injective (x : S) : Function.Injective (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.StalkFunctionField.stalkToField M x) :=
  M.bij.1.comp (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.StalkFunctionField.stalkToFunctionField_injective x)

theorem algebraMap_mem_range_stalkToField (x : S) (c : k) : algebraMap k K c ∈ (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.StalkFunctionField.stalkToField M x).range := M.kin x c

noncomputable def stalkImage (x : S) : Subalgebra k K :=
  { (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.StalkFunctionField.stalkToField M x).range with algebraMap_mem' := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.StalkFunctionField.algebraMap_mem_range_stalkToField M x }

theorem stalkSubalgebra_eq_stalkImage (x : S) : M.stalkSubalgebra x = Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.StalkFunctionField.stalkImage M x := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfFunctionField.stalkSubalgebra]
  have : (Set.range fun a : S.presheaf.stalk x => M.φ ((Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField x).hom a)) = (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.StalkFunctionField.stalkImage M x : Set K) := by
    ext y; simp [Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.StalkFunctionField.stalkImage, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.StalkFunctionField.stalkToField]
  rw [this, Algebra.adjoin_eq]

noncomputable def stalkEquiv (x : S) : S.presheaf.stalk x ≃+* M.stalkSubalgebra x :=
  (RingEquiv.ofBijective ((Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.StalkFunctionField.stalkToField M x).codRestrict (M.stalkSubalgebra x) (fun a => by
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.StalkFunctionField.stalkSubalgebra_eq_stalkImage]; exact ⟨a, rfl⟩))
    ⟨fun a b h => Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.StalkFunctionField.stalkToField_injective M x (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.StalkFunctionField.stalkSubalgebra_eq_stalkImage] at hy
      obtain ⟨a, rfl⟩ := hy
      exact ⟨a, rfl⟩⟩)

end StalkFunctionField

end Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels
