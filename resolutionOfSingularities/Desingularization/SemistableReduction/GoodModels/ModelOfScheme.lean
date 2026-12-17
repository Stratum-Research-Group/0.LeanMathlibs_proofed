import Desingularization.SemistableReduction.GoodModels.NormalizedBlowupModel
open AlgebraicGeometry CategoryTheory
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero

theorem modelOfScheme : ExistsSeparatedModelOfIsSeparated.{u} := by
  intro k _ vk O' _ κ' Ks _ _ Z _ pz MZ hsep hfn
  refine ⟨{ toValuedFunctionFieldModel := MZ, sep := ?_, kinG := ?_ }, rfl⟩
  · rw [show Limits.terminal.from Z = pz ≫ Limits.terminal.from _ from Limits.terminal.hom_ext _ _]
    infer_instance
  · intro c
    refine ⟨pz.appTop ((Scheme.ΓSpecIso (CommRingCat.of O')).inv (κ'.symm c)), ?_⟩
    have := hfn (κ'.symm c)
    simp only [RingEquiv.apply_symm_apply] at this
    exact this

theorem genericPoint_model : GenericPointNotOverClosedPoint.{u} := by
  intro k _ vk O' _ _ _ κ' Ks _ _ Z _ pz MZ hfn h
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O'
  set s := (Scheme.ΓSpecIso (CommRingCat.of O')).inv ϖ
  have h1 : pz (genericPoint Z) ∉ (Spec (CommRingCat.of O')).basicOpen s := by
    rw [basicOpen_eq_of_affine, h]
    intro hm
    exact hm ((IsLocalRing.mem_maximalIdeal _).2 hϖ.not_isUnit)
  have h2 : genericPoint Z ∉ Z.basicOpen (pz.appTop s) := by
    rw [← Scheme.preimage_basicOpen_top]; exact h1
  have h3 : ¬ IsUnit (Z.presheaf.germ ⊤ (genericPoint Z) trivial (pz.appTop s)) := by
    rw [← Scheme.mem_basicOpen_top]; exact h2
  have h4 : Z.presheaf.germ ⊤ (genericPoint Z) trivial (pz.appTop s) = 0 := by
    by_contra hne
    exact h3 (isUnit_iff_ne_zero.2 hne)
  have h5 := hfn ϖ
  simp only [ValuedFunctionFieldModel.baseFunction] at h5
  change MZ.φ ((Z.presheaf.germ ⊤ (genericPoint Z) trivial).hom (pz.appTop.hom s)) = _ at h5
  rw [show (Z.presheaf.germ ⊤ (genericPoint Z) trivial).hom (pz.appTop.hom s) = 0 from h4, map_zero] at h5
  have h6 : ((κ' ϖ : vk.integer) : k) ≠ 0 := by
    intro h0
    exact hϖ.ne_zero (κ'.injective (by rw [map_zero]; exact Subtype.ext h0))
  exact h6 ((map_eq_zero_iff _ (algebraMap k Ks).injective).1 h5.symm)

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero
