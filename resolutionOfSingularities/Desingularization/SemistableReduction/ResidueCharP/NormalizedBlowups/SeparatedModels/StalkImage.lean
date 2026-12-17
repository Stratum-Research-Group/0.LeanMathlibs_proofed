import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.SeparatedModel
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelProperties
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.BlowupModels
open Desingularization.SemistableReduction.SchemeModels Desingularization.RegularLocalRings Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u

namespace StalkFunctionField

section
variable {S : Scheme.{u}} [IsIntegral S]

theorem stalkToFunctionField_injective (x : S) : Function.Injective (stalkToFunctionField x).hom := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨U, hxU, a, rfl⟩ := S.presheaf.exists_germ_eq t
  have hg : ((S.presheaf.germ U x hxU) ≫ stalkToFunctionField x).hom a = 0 := by
    simpa using ht
  rw [stalkToFunctionField, TopCat.Presheaf.germ_stalkSpecializes] at hg
  have ha : a = 0 :=
    germ_injective_of_isIntegral S (genericPoint S) _ (hg.trans (map_zero _).symm)
  simp [ha]

theorem stalkToFunctionField_germ (x : S) (U : S.Opens) (hx : x ∈ U) (a : Γ(S, U)) :
    (stalkToFunctionField x).hom ((S.presheaf.germ U x hx).hom a) =
      (S.presheaf.germ U (genericPoint S) (((genericPoint_spec S).mem_open_set_iff U.isOpen).mpr
        ⟨x, trivial, hx⟩)).hom a := by
  rw [stalkToFunctionField, ← ConcreteCategory.comp_apply, TopCat.Presheaf.germ_stalkSpecializes]
end

variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K]
  [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : SeparatedModel S vk K)

noncomputable def stalkToField (x : S) : S.presheaf.stalk x →+* K := M.φ.comp (stalkToFunctionField x).hom

theorem stalkToField_injective (x : S) : Function.Injective (stalkToField M x) :=
  M.bij.1.comp (stalkToFunctionField_injective x)

theorem algebraMap_mem_range (x : S) (c : vk.integer) :
    algebraMap k K c ∈ (stalkToField M x).range := M.kin x c

noncomputable def stalkImage (x : S) : Subalgebra vk.integer K :=
  { (stalkToField M x).range with algebraMap_mem' := algebraMap_mem_range M x }

theorem stalkSubalgebra_eq_stalkImage (x : S) : M.stalkSubalgebra x = stalkImage M x := by
  rw [ValuedFunctionFieldModel.stalkSubalgebra]
  have : (Set.range fun a : S.presheaf.stalk x => M.φ ((stalkToFunctionField x).hom a)) = (stalkImage M x : Set K) := by
    ext y; simp [stalkImage, stalkToField]
  rw [this, Algebra.adjoin_eq]

noncomputable def stalkEquiv (x : S) : S.presheaf.stalk x ≃+* M.stalkSubalgebra x :=
  (RingEquiv.ofBijective ((stalkToField M x).codRestrict (M.stalkSubalgebra x) (fun a => by
      rw [stalkSubalgebra_eq_stalkImage]; exact ⟨a, rfl⟩))
    ⟨fun a b h => stalkToField_injective M x (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
      rw [stalkSubalgebra_eq_stalkImage] at hy
      obtain ⟨a, rfl⟩ := hy
      exact ⟨a, rfl⟩⟩)

end StalkFunctionField

end Desingularization.SemistableReduction.BlowupModels
