import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.Subschemes
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.EtaleOpenExtension
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleExtensionOfUnramified
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exists_etale_extension_of_unramified (p : ℕ) [Fact p.Prime] (R : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.ExistsEtaleExtensionOfUnramified.{u} p R := by
  intro V Y _ e he g hg J β hβu _ hT hu z
  haveI := he; haveI := hg; haveI := hβu
  obtain ⟨W1, h1, hxW1, hh1, hC1, hcomp⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.exists_etale_open_extending_unramified V Y e g J β hT hu z
  let O : W1.toScheme.Opens := h1 ⁻¹ᵁ e.opensRange
  let W : V.Opens := W1.ι ''ᵁ O
  obtain ⟨k1, hk1, -, -, hk1r⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.exists_subscheme_map_of_comap J W1.ι (J.comap W1.ι) rfl
  have hz1 : z ∈ Set.range k1 := by
    rw [hk1r]
    show J.subschemeι z ∈ Set.range W1.ι
    rw [Scheme.Opens.range_ι]
    exact hxW1
  obtain ⟨z1, rfl⟩ := hz1
  have hc1 := hcomp _ (J.comap W1.ι).subschemeι k1 hk1.symm
  have hw1O : (J.comap W1.ι).subschemeι z1 ∈ O := by
    show h1 ((J.comap W1.ι).subschemeι z1) ∈ Set.range e
    rw [← Scheme.Hom.comp_apply, hc1]
    exact ⟨β (k1 z1), by simp⟩
  have hxW : J.subschemeι (k1 z1) ∈ W := by
    rw [← Scheme.Hom.comp_apply, hk1, Scheme.Hom.comp_apply]
    exact ⟨_, hw1O, rfl⟩
  have hrange : Set.range (O.ι ≫ h1) ⊆ Set.range e := by
    rintro _ ⟨w, rfl⟩
    have hw : O.ι w ∈ (O : Set W1.toScheme) := by
      rw [← Scheme.Opens.range_ι]
      exact ⟨w, rfl⟩
    exact hw
  let γ : W.toScheme ⟶ Y :=
    (W1.ι.isoImage O).inv ≫ IsOpenImmersion.lift e (O.ι ≫ h1) hrange
  have hγe : γ ≫ e = (W1.ι.isoImage O).inv ≫ O.ι ≫ h1 := by
    simp only [γ, Category.assoc, IsOpenImmersion.lift_fac]
  have hWι : (W1.ι.isoImage O).inv ≫ O.ι ≫ W1.ι = W.ι := Scheme.Hom.isoImage_inv_ι W1.ι O
  obtain ⟨k, hk, -, -, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.exists_subscheme_map_of_comap J W.ι (J.comap W.ι) rfl
  have hcoord : ∀ c : Γ(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R, ⊤),
      (∀ k, c = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R k → h1.appTop c = (W1.ι ≫ g ≫ e).appTop c) →
      ∀ k, c = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R k → (γ ≫ e).appTop c = (W.ι ≫ g ≫ e).appTop c := by
    intro c hc k hk'
    rw [hγe, ← hWι]
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at hc ⊢
    rw [hc k hk']
  refine ⟨W, γ, k, hxW, ?_, ?_, ?_, hk, ?_⟩
  · haveI : Etale (γ ≫ e) := by rw [hγe]; infer_instance
    haveI : FormallyUnramified e := by
      have : Etale e := inferInstance
      infer_instance
    exact Etale.of_comp γ e
  · exact hcoord _ (fun k hk' => hk' ▸ hC1 k) 0 rfl
  · exact hcoord _ (fun k hk' => hk' ▸ hC1 k) 1 rfl
  · rw [← cancel_mono e, Category.assoc, Category.assoc, Category.assoc,
      IsOpenImmersion.lift_fac]
    have := hcomp _ ((J.comap W.ι).subschemeι ≫ (W1.ι.isoImage O).inv ≫ O.ι) k (by
      rw [Category.assoc, Category.assoc, hWι]
      exact hk.symm)
    simpa only [Category.assoc] using this

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleExtensionOfUnramified
