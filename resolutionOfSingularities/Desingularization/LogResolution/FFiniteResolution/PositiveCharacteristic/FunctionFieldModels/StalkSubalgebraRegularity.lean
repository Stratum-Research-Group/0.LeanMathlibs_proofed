import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.FunctionFieldModelProperties
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u

namespace VarietyCharts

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

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S]
  (M : FunctionFieldModel S k K)

noncomputable def stalkToField (x : S) : S.presheaf.stalk x →+* K := M.φ.comp (stalkToFunctionField x).hom

theorem stalkToField_injective (x : S) : Function.Injective (stalkToField M x) :=
  M.bij.1.comp (stalkToFunctionField_injective x)

theorem algebraMap_mem_range_stalkToField (x : S) (c : k) : algebraMap k K c ∈ (stalkToField M x).range := by
  rw [← M.kcomp c]
  refine ⟨(S.presheaf.germ ⊤ x (show x ∈ (⊤ : S.Opens) from trivial)).hom
    (M.s.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)), ?_⟩
  simp only [stalkToField, RingHom.comp_apply]
  exact congrArg M.φ (stalkToFunctionField_germ x ⊤ _ _)

noncomputable def stalkImage (x : S) : Subalgebra k K :=
  { (stalkToField M x).range with algebraMap_mem' := algebraMap_mem_range_stalkToField M x }

theorem stalkSubalgebra_eq_stalkImage (x : S) : M.stalkSubalgebra x = stalkImage M x := by
  rw [FunctionFieldModel.stalkSubalgebra]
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

end VarietyCharts

theorem stalkRegularNormalIffSubalgebra (k : Type u) [Field k] : StalkRegularNormalIffSubalgebra k := by
  intro K _ _ S _ M x
  let e := VarietyCharts.stalkEquiv M x
  refine ⟨⟨fun h => IsRegularLocalRing.of_ringEquiv e,
      fun h => IsRegularLocalRing.of_ringEquiv e.symm⟩,
    ⟨fun h => h.of_equiv e, fun h => h.of_equiv e.symm⟩⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
