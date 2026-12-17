import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.FirstHomologyCotangent.Composition
open Algebra Polynomial KaehlerDifferential
open scoped TensorProduct
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.CohomologicalFlatness

theorem good_iff_of_equiv : CohomologicallyFlatOfEquiv.{u} := by
  intro A B B' B'' _ _ _ _ _ _ _ _ _ _ _ e h
  let _ : Algebra B' B'' := e.toRingEquiv.toRingHom.toAlgebra
  have t1 : IsScalarTower B B' B'' := IsScalarTower.of_algebraMap_eq fun x => (e.commutes x).symm
  have t2 : IsScalarTower A B' B'' := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply A B B'', IsScalarTower.algebraMap_apply A B B']
    exact (e.commutes _).symm
  have l0 : IsLocalization (⊥ : Submonoid B') B' := IsLocalization.self (by
    intro x hx
    rw [Submonoid.mem_bot] at hx
    rw [hx]
    exact isUnit_one)
  have l1 : IsLocalization (⊥ : Submonoid B') B'' :=
    IsLocalization.isLocalization_of_algEquiv (⊥ : Submonoid B')
      (AlgEquiv.ofRingEquiv (f := e.toRingEquiv) fun _ => rfl)
  exact isCohomologicallyFlat_comp A B B' B'' h (good_localization A B' B'' (⊥ : Submonoid B'))

theorem flat_of_cover (B B' : Type u) [CommRing B] [CommRing B'] [Algebra B B']
    (h : ∀ S : Finset B', ∃ R : Subalgebra B B', (∀ a ∈ S, a ∈ R) ∧ Module.Flat B R) :
    Module.Flat B B' := by
  classical
  refine Module.Flat.of_forall_isTrivialRelation fun {l f x} hfx => ?_
  obtain ⟨R, hR, hflat⟩ := h (Finset.univ.image x)
  have hx : ∀ i, x i ∈ R := fun i => hR _ (Finset.mem_image_of_mem x (Finset.mem_univ i))
  have h0 : ∑ i, f i • (⟨x i, hx i⟩ : R) = 0 := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    exact hfx
  obtain ⟨κ, a, y, h1, h2⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero h0
  refine ⟨κ, a, fun j => (y j : B'), fun i => ?_, h2⟩
  have := congrArg (Subtype.val : R → B') (h1 i)
  rw [AddSubmonoidClass.coe_finsetSum] at this
  exact this

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.CohomologicalFlatness
