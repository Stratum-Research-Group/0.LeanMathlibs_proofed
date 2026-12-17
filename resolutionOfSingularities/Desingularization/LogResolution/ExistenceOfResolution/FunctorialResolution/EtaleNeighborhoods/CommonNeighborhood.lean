import Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.AffineQuasiProjective
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.EmbeddedSetup
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.FlatNonZeroDivisors
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.Subschemes
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChangeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.CommonNeighborhood
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.comp_eq_of_subscheme_eq {X Y Z : Scheme.{u}} {J : X.IdealSheafData} {m : Y ⟶ X} {L₁ L₂ : Y.IdealSheafData}
    (h12 : L₁ = L₂) {γ : Y ⟶ Z} {β : J.subscheme ⟶ Z} (k : L₂.subscheme ⟶ J.subscheme)
    (hk : k ≫ J.subschemeι = L₂.subschemeι ≫ m) (hkγ : L₂.subschemeι ≫ γ = k ≫ β)
    (k₁ : L₁.subscheme ⟶ J.subscheme) (hk₁ : k₁ ≫ J.subschemeι = L₁.subschemeι ≫ m) :
    L₁.subschemeι ≫ γ = k₁ ≫ β := by
  subst h12
  have hkk : k₁ = k := by rw [← cancel_mono J.subschemeι, hk, hk₁]
  rw [hkk, hkγ]

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.comp_app_top_apply {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (t : Γ(Z, ⊤)) :
    (f ≫ g).appTop t = f.appTop (g.appTop t) := by
  rw [Scheme.Hom.comp_appTop]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.common_etale_neighborhood_of_torsion_free_flat (h04 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.EtaleOverClosedSubschemeExtends.{u}) (hL : ∀ R, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.ExistsEtaleExtensionOfUnramified.{u} p R) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalOfSmooth.{u})
    (hRd : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedOfSmooth.{u}) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GenericPointsPreimageIffOfFlat.{u}) (hTF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.NonZeroDivisorModuloIdealOfFlat.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleNeighborhood.{u} p := by
  intro E R e he heT F a b ha hb hT hu z
  obtain ⟨V, al₀, ι₀, hVa, hal₀, hι₀, ⟨z₀, rfl⟩, hC₀⟩ := h04 E.EE F E.I a ha z
  have : Etale al₀ := hal₀
  have : Etale a := ha
  have : Etale b := hb
  have : IsOpenImmersion ι₀ := hι₀
  have : IsOpenImmersion e := he
  have : IsAffine V := hVa
  have : IsOpenImmersion (pullback.diagonal E.I.subschemeι) := inferInstance
  have : FormallyUnramified E.I.subschemeι := inferInstance
  have : FormallyUnramified (b ≫ E.I.subschemeι) :=
    MorphismProperty.comp_mem @FormallyUnramified _ _ inferInstance inferInstance
  have : FormallyUnramified (ι₀ ≫ b ≫ E.I.subschemeι) :=
    MorphismProperty.comp_mem @FormallyUnramified _ _ inferInstance inferInstance
  have hTβ : ((ι₀ ≫ b ≫ E.I.subschemeι) ≫ e).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0) =
      ((E.I.comap al₀).subschemeι ≫ al₀ ≫ e).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0) := by
    rw [← Category.assoc ((E.I.comap al₀).subschemeι), hC₀]
    simp only [Category.assoc]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.comp_app_top_apply ι₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.comp_app_top_apply ι₀, hT]
  have huβ : ((ι₀ ≫ b ≫ E.I.subschemeι) ≫ e).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 1) =
      ((E.I.comap al₀).subschemeι ≫ al₀ ≫ e).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 1) := by
    rw [← Category.assoc ((E.I.comap al₀).subschemeι), hC₀]
    simp only [Category.assoc]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.comp_app_top_apply ι₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.comp_app_top_apply ι₀, hu]
  obtain ⟨W, γ, k, hzW, hγ, hγT, -, hk, hkγ⟩ := hL R V E.EE e he al₀ hal₀ (E.I.comap al₀)
    (ι₀ ≫ b ≫ E.I.subschemeι) inferInstance inferInstance hTβ huβ z₀
  have : Etale γ := hγ
  obtain ⟨k₁, hk₁, hk₁o, -, hk₁r⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.exists_subscheme_map_of_comap (E.I.comap al₀) W.ι (E.I.comap (W.ι ≫ al₀))
    (Scheme.IdealSheafData.comap_comp _ _ _)
  have : IsOpenImmersion k₁ := hk₁o inferInstance
  have hkγ' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.comp_eq_of_subscheme_eq (Scheme.IdealSheafData.comap_comp E.I W.ι al₀) k hk hkγ k₁ hk₁
  have hh : (k₁ ≫ ι₀ ≫ b) ≫ E.I.subschemeι = (E.I.comap (W.ι ≫ al₀)).subschemeι ≫ γ := by
    rw [hkγ']; simp only [Category.assoc]
  have hw : (E.I.comap al₀).subschemeι z₀ ∈ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]; exact hzW
  obtain ⟨w, hw⟩ : z₀ ∈ Set.range k₁ := by rw [hk₁r]; exact hw
  obtain ⟨O, hwO, hO, hOeq⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.exists_affineOpen_comap_eq_of_etale_section (W.ι ≫ al₀) γ E.I (k₁ ≫ ι₀ ≫ b) hh w
  have : IsAffine O.toScheme := hO
  let U := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.embeddedSetupOfEtale hN hRd hG hTF E O.toScheme (O.ι ≫ W.ι ≫ al₀)
  have hUI : U.I = E.I.comap (O.ι ≫ W.ι ≫ al₀) := rfl
  obtain ⟨k₂, hk₂, hk₂o, -, hk₂r⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.exists_subscheme_map_of_comap (E.I.comap (W.ι ≫ al₀)) O.ι
    (E.I.comap (O.ι ≫ W.ι ≫ al₀)) (Scheme.IdealSheafData.comap_comp _ _ _)
  have : IsOpenImmersion k₂ := hk₂o inferInstance
  have hUaff : IsAffine U.EE := hO
  have hE0 : Etale (W.ι ≫ al₀) := inferInstance
  have hE1 : Etale (O.ι ≫ W.ι ≫ al₀) := inferInstance
  have hE2 : Etale (O.ι ≫ γ) := inferInstance
  have hS2 : Smooth (O.ι ≫ γ) := inferInstance
  have hOI : IsOpenImmersion (k₂ ≫ k₁ ≫ ι₀) := inferInstance
  have hUlft : LocallyOfFiniteType U.s := U.lft
  have hQP : _root_.Desingularization.LogResolution.ExistenceOfResolution.IsQuasiProjectiveOver U.s := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.isQuasiProjectiveOver_of_isAffine U.s
  have hMa : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsSetupHom (E := E) (E' := U) (O.ι ≫ W.ι ≫ al₀) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.isSetupHom_embeddedSetupOfEtale hN hRd hG hTF E O.toScheme (O.ι ≫ W.ι ≫ al₀)
  have hTT : (O.ι ≫ γ).appTop E.T = 1 * (O.ι ≫ W.ι ≫ al₀).appTop E.T := by
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.comp_app_top_apply] at hγT ⊢
    rw [one_mul, ← heT, hγT]
  have hMb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsSetupHom (E := E) (E' := U) (O.ι ≫ γ) := ⟨hS2, ⟨1, isUnit_one, hTT⟩, hUI.trans hOeq⟩
  have hrange : ι₀ z₀ ∈ Set.range (k₂ ≫ k₁ ≫ ι₀) := by
    have hwO' : (E.I.comap (W.ι ≫ al₀)).subschemeι w ∈ Set.range O.ι := by
      rw [Scheme.Opens.range_ι]; exact hwO
    rw [← Set.mem_preimage, ← hk₂r] at hwO'
    obtain ⟨w', hw'⟩ := hwO'
    exact ⟨w', by show ι₀ (k₁ (k₂ w')) = ι₀ z₀; rw [hw', hw]⟩
  have hca : (E.I.comap (O.ι ≫ W.ι ≫ al₀)).subschemeι ≫ O.ι ≫ W.ι ≫ al₀ =
      (k₂ ≫ k₁ ≫ ι₀) ≫ a ≫ E.I.subschemeι := by
    calc (E.I.comap (O.ι ≫ W.ι ≫ al₀)).subschemeι ≫ O.ι ≫ W.ι ≫ al₀
          = ((E.I.comap (O.ι ≫ W.ι ≫ al₀)).subschemeι ≫ O.ι) ≫ W.ι ≫ al₀ := by
          rw [Category.assoc]
      _ = (k₂ ≫ (E.I.comap (W.ι ≫ al₀)).subschemeι) ≫ W.ι ≫ al₀ := by rw [hk₂]
      _ = k₂ ≫ ((E.I.comap (W.ι ≫ al₀)).subschemeι ≫ W.ι) ≫ al₀ := by
          simp only [Category.assoc]
      _ = k₂ ≫ (k₁ ≫ (E.I.comap al₀).subschemeι) ≫ al₀ := by rw [hk₁]
      _ = k₂ ≫ k₁ ≫ ((E.I.comap al₀).subschemeι ≫ al₀) := by simp only [Category.assoc]
      _ = (k₂ ≫ k₁ ≫ ι₀) ≫ a ≫ E.I.subschemeι := by rw [hC₀]; simp only [Category.assoc]
  have hcb : (E.I.comap (O.ι ≫ W.ι ≫ al₀)).subschemeι ≫ O.ι ≫ γ =
      (k₂ ≫ k₁ ≫ ι₀) ≫ b ≫ E.I.subschemeι := by
    calc (E.I.comap (O.ι ≫ W.ι ≫ al₀)).subschemeι ≫ O.ι ≫ γ
          = ((E.I.comap (O.ι ≫ W.ι ≫ al₀)).subschemeι ≫ O.ι) ≫ γ := by rw [Category.assoc]
      _ = k₂ ≫ ((E.I.comap (W.ι ≫ al₀)).subschemeι ≫ γ) := by
          rw [← Category.assoc k₂, hk₂]
      _ = (k₂ ≫ k₁ ≫ ι₀) ≫ b ≫ E.I.subschemeι := by rw [← hh]; simp only [Category.assoc]
  exact ⟨U, O.ι ≫ W.ι ≫ al₀, O.ι ≫ γ, k₂ ≫ k₁ ≫ ι₀, hE1, hE2, hMa, hMb, hQP, hOI, hrange,
    hca, hcb⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.common_etale_neighborhood (h04 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.EtaleOverClosedSubschemeExtends.{u}) (hL : ∀ R, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.ExistsEtaleExtensionOfUnramified.{u} p R) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalOfSmooth.{u})
    (hRd : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedOfSmooth.{u}) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GenericPointsPreimageIffOfFlat.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleNeighborhood.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.common_etale_neighborhood_of_torsion_free_flat h04 hL hN hRd hG _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.nonZeroDivisor_modulo_ideal_of_flat

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.CommonNeighborhood
