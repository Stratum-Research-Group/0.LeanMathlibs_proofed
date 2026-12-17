import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.AffineBlowupChartPreimages
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.ChartFractionBasicOpens
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.AffineBlowupSections
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.fromSpec_appLE_top {S : Scheme.{u}} {U : S.Opens} (hU : IsAffineOpen U)
    (e : (⊤ : (Spec Γ(S, U)).Opens) ≤ hU.fromSpec ⁻¹ᵁ U) :
    hU.fromSpec.appLE U ⊤ e = (Scheme.ΓSpecIso Γ(S, U)).inv := by
  rw [Scheme.Hom.appLE, IsAffineOpen.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
  have hid : ((eqToHom hU.fromSpec_preimage_self).op ≫ (homOfLE e).op) =
      𝟙 (Opposite.op (⊤ : (Spec Γ(S, U)).Opens)) := by
    apply Quiver.Hom.unop_inj
    exact Subsingleton.elim _ _
  rw [hid, CategoryTheory.Functor.map_id, Category.comp_id]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.comap_fromSpec_eq_specIdealSheaf {S : Scheme.{u}} (K : S.IdealSheafData) {U : S.Opens} (hU : IsAffineOpen U) :
    K.comap hU.fromSpec = _root_.Desingularization.Blowup.specIdealSheaf (K.ideal ⟨U, hU⟩) := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  have e : (⊤ : (Spec Γ(S, U)).Opens) ≤ hU.fromSpec ⁻¹ᵁ U := by
    rw [hU.fromSpec_preimage_self]
  rw [_root_.Desingularization.Blowup.specIdealSheaf_ideal_top,
    _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE K hU.fromSpec ⟨U, hU⟩ ⟨⊤, isAffineOpen_top _⟩ e,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.fromSpec_appLE_top]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.exists_affineBlowup_openImmersion {S B : Scheme.{u}} {b : B ⟶ S} {K : S.IdealSheafData} (hb : _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf b K)
    {U : S.Opens} (hU : IsAffineOpen U) :
    ∃ ιY : _root_.Desingularization.Blowup.affineBlowup (K.ideal ⟨U, hU⟩) ⟶ B, IsOpenImmersion ιY ∧ Set.range ιY.base = (b ⁻¹ᵁ U : Set B) ∧
      ιY ≫ b = _root_.Desingularization.Blowup.AffineBlowup.toSpec (K.ideal ⟨U, hU⟩) ≫ hU.fromSpec := by
  have hbU := hb.pullback_snd_of_isOpenImmersion hU.fromSpec
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.comap_fromSpec_eq_specIdealSheaf] at hbU
  obtain ⟨e, he⟩ := _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf.exists_iso (_root_.Desingularization.Blowup.isBlowupAlongIdealSheaf_affineBlowup_toSpec (K.ideal ⟨U, hU⟩)) hbU
  refine ⟨e.hom ≫ pullback.fst b hU.fromSpec, inferInstance, ?_, ?_⟩
  · have h1 := Scheme.Hom.opensRange_comp_of_isIso e.hom (pullback.fst b hU.fromSpec)
    rw [Scheme.Hom.opensRange_pullbackFst, hU.opensRange_fromSpec] at h1
    exact congrArg (fun W : B.Opens => (W : Set B)) h1
  · rw [Category.assoc, pullback.condition, ← Category.assoc, he]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.affineBlowup_appLE_eq {S : Scheme.{u}} {U : S.Opens} (hU : IsAffineOpen U) {I : Ideal Γ(S, U)}
    (h : _root_.Desingularization.Blowup.affineBlowup I ⟶ S) (hh : h = _root_.Desingularization.Blowup.AffineBlowup.toSpec I ≫ hU.fromSpec) (V : (_root_.Desingularization.Blowup.affineBlowup I).Opens)
    (e' : V ≤ h ⁻¹ᵁ U) (r : Γ(S, U)) :
    h.appLE U V e' r = _root_.Desingularization.Blowup.sectionsRingHom (_root_.Desingularization.Blowup.AffineBlowup.toSpec I) V r := by
  subst hh
  have e1 : (⊤ : (Spec Γ(S, U)).Opens) ≤ hU.fromSpec ⁻¹ᵁ U := by
    rw [hU.fromSpec_preimage_self]
  have h := Scheme.Hom.appLE_comp_appLE (_root_.Desingularization.Blowup.AffineBlowup.toSpec I) hU.fromSpec U ⊤ V e1
    (le_top.trans (Scheme.Hom.preimage_top _).ge)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.fromSpec_appLE_top] at h
  rw [_root_.Desingularization.Blowup.sectionsRingHom_apply]
  have h2 := congrArg (fun φ => φ.hom r) h
  simp only [CommRingCat.comp_apply] at h2
  exact h2.symm

end

end
end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.AffineBlowupSections
