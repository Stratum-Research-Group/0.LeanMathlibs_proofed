import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.FirstHomologyCotangent.Defs
open Algebra KaehlerDifferential
open scoped TensorProduct
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.CohomologicalFlatness

theorem lift_injective_comp {B B' B'' M N N' : Type*} [CommRing B] [CommRing B'] [CommRing B''] [Algebra B B'] [Algebra B B'']
    [Algebra B' B''] [IsScalarTower B B' B''] [AddCommGroup M] [AddCommGroup N] [AddCommGroup N'] [Module B M] [Module B N]
    [Module B' N] [IsScalarTower B B' N] [Module B N'] [Module B' N'] [Module B'' N'] [IsScalarTower B B' N']
    [IsScalarTower B B'' N'] [IsScalarTower B' B'' N'] [Module.Flat B' B''] (f : M →ₗ[B] N) (g : N →ₗ[B'] N')
    (hf : Function.Injective (f.liftBaseChange B')) (hg : Function.Injective (g.liftBaseChange B'')) :
    Function.Injective ((g.restrictScalars B ∘ₗ f).liftBaseChange B'') := by
  let e := TensorProduct.AlgebraTensorModule.cancelBaseChange B B' B'' B'' M
  have key : ∀ x, (g.restrictScalars B ∘ₗ f).liftBaseChange B'' (e x)
      = g.liftBaseChange B'' (LinearMap.lTensor B'' (f.liftBaseChange B') x) := by
    intro x
    induction x with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul c y =>
      induction y with
      | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
      | tmul b m =>
        simp only [e, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, LinearMap.liftBaseChange_tmul,
          LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearMap.restrictScalars_apply, map_smul]
        rw [smul_comm, smul_assoc]
  have h2 : Function.Injective (fun x => (g.restrictScalars B ∘ₗ f).liftBaseChange B'' (e x)) := by
    intro x y hxy
    simp only [key] at hxy
    exact Module.Flat.lTensor_preserves_injective_linearMap (M := B'') _ hf (hg hxy)
  intro x y hxy
  have := @h2 (e.symm x) (e.symm y) (by simpa using hxy)
  exact e.symm.injective this

theorem firstHomologyCotangentMap_comp (A B B' B'' : Type u) [CommRing A] [CommRing B] [CommRing B'] [CommRing B''] [Algebra A B] [Algebra A B']
    [Algebra A B''] [Algebra B B'] [Algebra B B''] [Algebra B' B''] [IsScalarTower A B B'] [IsScalarTower A B B'']
    [IsScalarTower A B' B''] [IsScalarTower B B' B''] :
    (H1Cotangent.map A A B' B'').restrictScalars B ∘ₗ H1Cotangent.map A A B B' = H1Cotangent.map A A B B'' := by
  rw [H1Cotangent.map, H1Cotangent.map, H1Cotangent.map, ← Extension.H1Cotangent.map_comp, Extension.H1Cotangent.map_eq]

theorem isCohomologicallyFlat_comp : CohomologicallyFlatStableUnderComposition.{u} := by
  intro A B B' B'' _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h'
  have := h.flat
  have := h'.flat
  refine ⟨Module.Flat.trans B B' B'', Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.CotangentHomology.firstCotangentHomology_subsingleton_comp_of_flat B B' B'' h.h1 h'.h1, ?_⟩
  rw [baseFirstCohomology, ← firstHomologyCotangentMap_comp A B B' B'']
  exact lift_injective_comp _ _ h.inj h'.inj

theorem good_localization : CohomologicallyFlatOfLocalization.{u} := by
  intro A B B' _ _ _ _ _ _ _ M _
  have : FormallySmooth B B' := FormallySmooth.of_isLocalization M
  refine ⟨IsLocalization.flat B' M, inferInstance, ?_⟩
  rw [baseFirstCohomology, ← tensorH1CotangentOfIsLocalization_toLinearMap A B' M]
  exact LinearEquiv.injective _

theorem good_of_kaehlerDifferential : CohomologicallyFlatOfKaehlerDifferential.{u} := by
  intro A O O' _ _ _ _ _ _ _ h
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := (H1Cotangent.exact_δ_mapBaseChange A O O' x).1 hx
  have := h.h1
  rw [Subsingleton.elim y 0, map_zero]

theorem good_of_faithfullyFlat : CohomologicallyFlatOfFaithfullyFlat.{u} := by
  intro A O O' _ _ _ _ _ _ _ _ _ _ h
  have := h.flat
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

theorem firstHomologyCotangent_descent : DescentFirstCohomology.{u} := by
  intro A O O' _ _ _ _ _ _ _ _ h h0
  refine ⟨fun x y => ?_⟩
  apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := O) (B := O') (H1Cotangent A O)
  exact h.inj (Subsingleton.elim _ _)

theorem torsionFree_descent : DescentTorsionFree.{u} := by
  intro A O O' _ _ _ _ _ _ _ _ h h0
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).1 hx
  have := h.flat
  have ha' : algebraMap O O' a ∈ nonZeroDivisors O' := by
    have hr : IsSMulRegular O' (a : O) :=
      Module.Flat.isSMulRegular_of_isRegular (isRegular_iff_mem_nonZeroDivisors.2 a.2)
    rw [mem_nonZeroDivisors_iff_right]
    intro u hu
    apply hr
    change (a : O) • u = (a : O) • (0 : O')
    rw [smul_zero, Algebra.smul_def, mul_comm, hu]
  have h1 : mapBaseChange A O O' ((1 : O') ⊗ₜ[O] x) ∈ Submodule.torsion O' Ω[O'⁄A] := by
    refine (Submodule.mem_torsion_iff _).2 ⟨⟨_, ha'⟩, ?_⟩
    rw [Submonoid.mk_smul, ← map_smul, algebraMap_smul, ← TensorProduct.tmul_smul]
    change mapBaseChange A O O' ((1 : O') ⊗ₜ[O] (a • x)) = 0
    rw [ha, TensorProduct.tmul_zero, map_zero]
  rw [h0, Submodule.mem_bot] at h1
  have h2 := good_of_kaehlerDifferential A O O' h (h1.trans (map_zero _).symm)
  exact Module.FaithfullyFlat.tensorProduct_mk_injective (A := O) (B := O') Ω[O⁄A] (h2.trans (TensorProduct.tmul_zero _ _).symm)

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.CohomologicalFlatness
