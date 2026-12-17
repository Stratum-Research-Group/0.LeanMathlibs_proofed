import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.Defs
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.SubschemeSections
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.SubschemeSections.subschemeι_app_map_homOfLE {W : Scheme.{u}} (I : W.IdealSheafData) {V V' : W.Opens} (h : V' ≤ V) (f : Γ(W, V)) :
    (I.subscheme.presheaf.map (homOfLE (show I.subschemeι ⁻¹ᵁ V' ≤ I.subschemeι ⁻¹ᵁ V from
      fun _ hx => h hx)).op) ((I.subschemeι.app V).hom f) =
      (I.subschemeι.app V').hom (W.presheaf.map (homOfLE h).op f) := by
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply]
  congr 1
  exact congrArg (fun φ => ConcreteCategory.hom φ) (I.subschemeι.naturality (homOfLE h).op).symm

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.subschemeι_app_eq_zero_iff : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.SubschemeRestrictionKernelEqIdealSections.{u} := by
  intro W I V f
  constructor
  · intro h0 W' hW'
    rw [← Scheme.IdealSheafData.ker_subschemeι_app, RingHom.mem_ker, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.SubschemeSections.subschemeι_app_map_homOfLE I hW' f, h0,
      map_zero]
  · intro hf
    apply TopCat.Presheaf.section_ext I.subscheme.sheaf
    intro z hz
    have hzV : I.subschemeι.base z ∈ V := hz
    obtain ⟨_, ⟨W0, hW0, rfl⟩, hzW', hW'V⟩ :=
      W.isBasis_affineOpens.exists_subset_of_mem_open hzV V.isOpen
    let W' : W.affineOpens := ⟨W0, hW0⟩
    have hle : (W' : W.Opens) ≤ V := hW'V
    have hz' : z ∈ I.subschemeι ⁻¹ᵁ (W' : W.Opens) := hzW'
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.SubschemeSections.subschemeι_app_map_homOfLE I hle f
    have h2 : (I.subschemeι.app W').hom (W.presheaf.map (homOfLE hle).op f) = 0 := by
      rw [← RingHom.mem_ker, Scheme.IdealSheafData.ker_subschemeι_app]
      exact hf W' hle
    rw [h2] at h1
    have h3 := I.subscheme.presheaf.germ_res_apply (homOfLE (show I.subschemeι ⁻¹ᵁ (W' : W.Opens) ≤
      I.subschemeι ⁻¹ᵁ V from fun x hx => hle hx)) z hz' ((I.subschemeι.app V).hom f)
    rw [h1, map_zero] at h3
    exact h3.symm.trans (map_zero _).symm

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.SubschemeSections
