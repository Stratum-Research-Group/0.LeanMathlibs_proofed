import Desingularization.FunctorialResolution.FlatPullbacks.IdealSheaves.EffectiveCartierPullbacks
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GoodSetups.LocalPackages
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.SingularLocusIdealCanonical
import Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsSmoothPullback
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.TowerRuleMaps
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.GoodSetups.PullbackOfBases
universe u

section

open AlgebraicGeometry CategoryTheory

attribute [local instance] _root_.Desingularization.FunctorialResolution.GoodSetups.globalSectionsAlgebra

variable {k : Type u} [Field k] {s j : ℕ}

private lemma ideal_top_pullback (W W' : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hW : IsAffine W.variety.X) (hW' : IsAffine W'.variety.X) (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W' W) :
    W'.ideal.ideal ⟨⊤, isAffineOpen_top W'.variety.X⟩ = (W.ideal.ideal ⟨⊤, isAffineOpen_top W.variety.X⟩).map b.morphism.appTop.hom := by
  rw [b.ideal_eq_comap, _root_.Desingularization.FunctorialResolution.FlatPullbacks.IdealSheaves.ideal_comap_of_le _ _ ⟨⊤, isAffineOpen_top _⟩ ⟨⊤, isAffineOpen_top _⟩
    (fun _ _ => trivial)]
  congr 2
  exact Scheme.Hom.appLE_eq_app b.morphism

private lemma boundary_components_pullback (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) {W W' : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W' W) {r : ℕ} (cidx : Fin r ↪ ℕ)
    (h : ∀ m ∉ Set.range cidx, (R.tower W).B j m = ∅) : ∀ m ∉ Set.range cidx, (R.tower W').B j m = ∅ := by
  intro m hm
  obtain ⟨g, hg⟩ := R.tower_pullback W W' b
  rw [(hg j).2.2.2.2 m, h m hm, Set.preimage_empty]

private lemma ideal_map_map_comp {Y W W' : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W' W) (c : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W') (J : Ideal Γ(W.variety.X, ⊤)) :
    (J.map b.morphism.appTop.hom).map c.morphism.appTop.hom = J.map (c.comp b).morphism.appTop.hom := by
  rw [Ideal.map_map, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom.comp_f, Scheme.Hom.comp_appTop]
  rfl

private lemma canonical_ideal_pullback {W W' : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W' W) (𝔞 𝔟 : Ideal Γ(W.variety.X, ⊤)) {r : ℕ}
    (𝔡 : Fin r → Ideal Γ(W.variety.X, ⊤))
    (h : ∀ Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s, IsAffine Y.variety.X → ∀ b₁ b₂ : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W,
      𝔞.map b₁.morphism.appTop.hom = 𝔞.map b₂.morphism.appTop.hom ∧ 𝔟.map b₁.morphism.appTop.hom = 𝔟.map b₂.morphism.appTop.hom ∧
      ∀ D, (𝔡 D).map b₁.morphism.appTop.hom = (𝔡 D).map b₂.morphism.appTop.hom) :
    ∀ Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s, IsAffine Y.variety.X → ∀ b₁ b₂ : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W',
      (𝔞.map b.morphism.appTop.hom).map b₁.morphism.appTop.hom = (𝔞.map b.morphism.appTop.hom).map b₂.morphism.appTop.hom ∧
      (𝔟.map b.morphism.appTop.hom).map b₁.morphism.appTop.hom = (𝔟.map b.morphism.appTop.hom).map b₂.morphism.appTop.hom ∧
      ∀ D, ((𝔡 D).map b.morphism.appTop.hom).map b₁.morphism.appTop.hom = ((𝔡 D).map b.morphism.appTop.hom).map b₂.morphism.appTop.hom := by
  intro Y hY b₁ b₂
  have h' := h Y hY (b₁.comp b) (b₂.comp b)
  simp only [ideal_map_map_comp]
  exact h'

private noncomputable def sectionsAlgHom {W W' : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W' W) : Γ(W.variety.X, ⊤) →ₐ[k] Γ(W'.variety.X, ⊤) :=
  { b.morphism.appTop.hom with
    commutes' := fun c => by
      have h := congrArg (fun g : W'.variety.X ⟶ Spec (CommRingCat.of k) =>
        g.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)) b.comp_structureMorphism
      simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at h
      exact h }

private lemma polynomialBase_pullback [PerfectField k] (hB : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodPolynomialBaseSmoothPullback.{u}) {W W' : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (hW : IsAffine W.variety.X)
    (hW' : IsAffine W'.variety.X) (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W' W) {r : ℕ} (𝔞 𝔟 IS I : Ideal Γ(W.variety.X, ⊤)) (𝔡 : Fin r → Ideal Γ(W.variety.X, ⊤))
    (d : ℕ) (h : _root_.Desingularization.FunctorialResolution.GoodSetups.IsGoodPolynomialBase 𝔞 𝔟 IS I 𝔡 d) :
    _root_.Desingularization.FunctorialResolution.GoodSetups.IsGoodPolynomialBase (𝔞.map b.morphism.appTop.hom) (𝔟.map b.morphism.appTop.hom) (IS.map b.morphism.appTop.hom) (I.map b.morphism.appTop.hom)
      (fun D => (𝔡 D).map b.morphism.appTop.hom) d := by
  have := _root_.Desingularization.FunctorialResolution.GoodSetups.finiteType_global_sections W hW
  have := _root_.Desingularization.FunctorialResolution.GoodSetups.finiteType_global_sections W' hW'
  have := W.variety.reduced
  have := W'.variety.reduced
  have : Smooth b.morphism := b.smooth
  have hφ : b.morphism.appTop.hom.Smooth := HasRingHomProperty.appTop @Smooth b.morphism b.smooth
  exact hB k Γ(W.variety.X, ⊤) Γ(W'.variety.X, ⊤) (sectionsAlgHom b) hφ 𝔞 𝔟 IS I 𝔡 d h

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.base_pullback_of_smooth (hP : _root_.Desingularization.FunctorialResolution.GoodSetups.PushedFromNormalizationPullback.{u}) (hB : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodPolynomialBaseSmoothPullback.{u}) : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodBasePullsBack.{u} := by
  intro k _ _ p _ _ s j R W W' hW hW' b w w' 𝔞 𝔟 r cidx d 𝔡 hb hg hI
  refine ⟨hg, hI, hP k p s j R W W' hW hW' b 𝔞 cidx d 𝔡 hb.2.2.1, boundary_components_pullback R b cidx hb.2.2.2.1, ?_,
    canonical_ideal_pullback b 𝔞 𝔟 𝔡 hb.2.2.2.2.2⟩
  rw [← _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.singularLocusIdeal_map_eq _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.normalCrossings_smooth_pullback_iff k p s j R W W' hW hW' b, ideal_top_pullback W W' hW hW' b]
  exact polynomialBase_pullback hB hW hW' b _ _ _ _ _ d hb.2.2.2.2.1

end

end Desingularization.FunctorialResolution.GoodSetups.PullbackOfBases
