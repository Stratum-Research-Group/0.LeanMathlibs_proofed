import Desingularization.FunctorialResolution.IntegralClosurePowers.ChartFractions
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.Blowup

noncomputable section

universe u

namespace Desingularization.FunctorialResolution.IntegralClosurePowers

theorem fromSpec_appLE_top {S : Scheme.{u}} {U : S.Opens} (hU : IsAffineOpen U)
    (e : (⊤ : (Spec Γ(S, U)).Opens) ≤ hU.fromSpec ⁻¹ᵁ U) :
    hU.fromSpec.appLE U ⊤ e = (Scheme.ΓSpecIso Γ(S, U)).inv := by
  rw [Scheme.Hom.appLE, IsAffineOpen.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
  convert Category.comp_id _
  exact (Spec Γ(S, U)).presheaf.map_id _

private theorem ideal_comap_eq_map_appLE_of_image_eq {X Y : Scheme.{u}} (I : Y.IdealSheafData)
    (f : X ⟶ Y) [IsOpenImmersion f] (V : X.affineOpens) (W : Y.Opens) (hW : IsAffineOpen W)
    (hVW : f ''ᵁ (V : X.Opens) = W) (e : (V : X.Opens) ≤ f ⁻¹ᵁ W) :
    (I.comap f).ideal V = (I.ideal ⟨W, hW⟩).map (f.appLE W V e).hom := by
  subst hVW
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  have hφ : f.appLE (f ''ᵁ (V : X.Opens)) V e = (f.appIso V).hom := by
    rw [Scheme.Hom.appIso_hom']
  rw [hφ]
  apply le_antisymm
  · intro x hx
    have := Ideal.mem_map_of_mem (f.appIso (V : X.Opens)).hom.hom hx
    simpa [← CommRingCat.comp_apply] using this
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    simpa [Ideal.mem_comap, ← CommRingCat.comp_apply] using hx

theorem comap_fromSpec_eq_specIdealSheaf {S : Scheme.{u}} (K : S.IdealSheafData) {U : S.Opens} (hU : IsAffineOpen U) :
    K.comap hU.fromSpec = Desingularization.Blowup.specIdealSheaf (K.ideal ⟨U, hU⟩) := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [ideal_comap_eq_map_appLE_of_image_eq K hU.fromSpec ⟨⊤, isAffineOpen_top _⟩ U hU
    ((Scheme.Hom.image_top_eq_opensRange _).trans hU.opensRange_fromSpec) hU.fromSpec_preimage_self.ge, fromSpec_appLE_top,
    specIdealSheaf_ideal_top]
  rfl

theorem exists_affineBlowup_openImmersion {S B : Scheme.{u}} {b : B ⟶ S} {K : S.IdealSheafData} (hb : Desingularization.Blowup.IsBlowupAlongIdealSheaf b K)
    {U : S.Opens} (hU : IsAffineOpen U) :
    ∃ ιY : Desingularization.Blowup.affineBlowup (K.ideal ⟨U, hU⟩) ⟶ B, IsOpenImmersion ιY ∧ Set.range ιY.base = (b ⁻¹ᵁ U : Set B) ∧
      ιY ≫ b = Desingularization.Blowup.AffineBlowup.toSpec (K.ideal ⟨U, hU⟩) ≫ hU.fromSpec := by
  have h1 := hb.pullback_snd_of_isOpenImmersion hU.fromSpec
  rw [comap_fromSpec_eq_specIdealSheaf K hU] at h1
  obtain ⟨e, he⟩ := (isBlowupAlongIdealSheaf_affineBlowup_toSpec (K.ideal ⟨U, hU⟩)).exists_iso h1
  refine ⟨e.hom ≫ pullback.fst b hU.fromSpec, inferInstance, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      show b.base (pullback.fst b hU.fromSpec |>.base (e.hom.base y)) ∈ U
      rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
      have hm : hU.fromSpec ((pullback.snd b hU.fromSpec) (e.hom y)) ∈ Set.range hU.fromSpec := ⟨_, rfl⟩
      rwa [hU.range_fromSpec] at hm
    · intro hx
      have hx' : x ∈ Set.range (pullback.fst b hU.fromSpec) := by
        rw [Scheme.Pullback.range_fst, hU.range_fromSpec]
        exact hx
      obtain ⟨y, rfl⟩ := hx'
      refine ⟨e.inv.base y, ?_⟩
      show (e.inv ≫ e.hom ≫ pullback.fst b hU.fromSpec).base y = _
      rw [e.inv_hom_id_assoc]
  · rw [Category.assoc, pullback.condition, ← Category.assoc, he]

theorem appLE_eq_specSectionHom {S : Scheme.{u}} {U : S.Opens} (hU : IsAffineOpen U) {I : Ideal Γ(S, U)}
    (h : Desingularization.Blowup.affineBlowup I ⟶ S) (hh : h = Desingularization.Blowup.AffineBlowup.toSpec I ≫ hU.fromSpec) (V : (Desingularization.Blowup.affineBlowup I).Opens)
    (e' : V ≤ h ⁻¹ᵁ U) (r : Γ(S, U)) :
    h.appLE U V e' r = Desingularization.Blowup.sectionsRingHom (Desingularization.Blowup.AffineBlowup.toSpec I) V r := by
  subst hh
  have e₁ : (⊤ : (Spec Γ(S, U)).Opens) ≤ hU.fromSpec ⁻¹ᵁ U := hU.fromSpec_preimage_self.ge
  rw [← Scheme.Hom.appLE_comp_appLE _ _ U ⊤ V e₁ le_top, fromSpec_appLE_top, sectionsRingHom_apply]
  rfl

end Desingularization.FunctorialResolution.IntegralClosurePowers
