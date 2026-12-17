import Desingularization.FunctorialResolution.FlatPullbacks.IdealSheaves.EffectiveCartierPullbacks
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GoodSetups.SmoothnessCondition
import Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.SmoothBaseChange
import Desingularization.FunctorialResolution.GoodSetups.TraceCenterDefinitions
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.SingularLocusIdealCanonical
import Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsSmoothPullback
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.GoodSetups.Canonicity
open AlgebraicGeometry CategoryTheory

universe u

section

attribute [local instance] _root_.Desingularization.FunctorialResolution.GoodSetups.globalSectionsAlgebra

variable {k : Type u} [Field k] {s : ℕ}

private lemma finiteType_globalSections (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hW : IsAffine W.variety.X) : Algebra.FiniteType k Γ(W.variety.X, ⊤) := by
  have h1 : LocallyOfFiniteType W.variety.s := W.variety.lft
  have h2 : W.variety.s.appTop.hom.FiniteType := HasRingHomProperty.iff_of_isAffine.mp h1
  have h3 : (algebraMap k Γ(W.variety.X, ⊤)).FiniteType :=
    h2.comp (RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.symm.surjective)
  exact RingHom.finiteType_algebraMap.mp h3

private lemma input_ideal_top_map (W W' : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hW : IsAffine W.variety.X) (hW' : IsAffine W'.variety.X) (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W' W) :
    W'.ideal.ideal ⟨⊤, isAffineOpen_top W'.variety.X⟩ = (W.ideal.ideal ⟨⊤, isAffineOpen_top W.variety.X⟩).map b.morphism.appTop.hom := by
  rw [b.ideal_eq_comap, _root_.Desingularization.FunctorialResolution.FlatPullbacks.IdealSheaves.ideal_comap_of_le _ _ ⟨⊤, isAffineOpen_top _⟩ ⟨⊤, isAffineOpen_top _⟩
    (fun _ _ => trivial)]
  congr 2
  exact Scheme.Hom.appLE_eq_app b.morphism

private noncomputable def globalSectionsHom {W W' : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W' W) : Γ(W.variety.X, ⊤) →ₐ[k] Γ(W'.variety.X, ⊤) :=
  { b.morphism.appTop.hom with
    commutes' := fun c => by
      have h := congrArg (fun g : W'.variety.X ⟶ Spec (CommRingCat.of k) =>
        g.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)) b.comp_structureMorphism
      simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at h
      exact h }

private lemma traceCenterIdeal_map [PerfectField k] (hS : _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterIdealSmoothBaseChange.{u}) {W Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (hW : IsAffine W.variety.X)
    (hY : IsAffine Y.variety.X) [IsDomain Γ(W.variety.X, ⊤)] (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W) {r : ℕ} (𝔞 IS I : Ideal Γ(W.variety.X, ⊤))
    (ID : Fin r → Ideal Γ(W.variety.X, ⊤)) (m : ℕ) :
    (_root_.Desingularization.FunctorialResolution.GoodSetups.traceCenterIdeal 𝔞 IS I ID m).map b.morphism.appTop.hom = _root_.Desingularization.FunctorialResolution.GoodSetups.traceCenterIdeal (𝔞.map b.morphism.appTop.hom) (IS.map b.morphism.appTop.hom)
      (I.map b.morphism.appTop.hom) (fun D => (ID D).map b.morphism.appTop.hom) m := by
  have := finiteType_globalSections W hW
  have := finiteType_globalSections Y hY
  have := Y.variety.reduced
  have : Smooth b.morphism := b.smooth
  have hφ : b.morphism.appTop.hom.Smooth := HasRingHomProperty.appTop @Smooth b.morphism b.smooth
  exact hS k Γ(W.variety.X, ⊤) Γ(Y.variety.X, ⊤) (globalSectionsHom b) hφ 𝔞 IS I ID m

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.traceCenter_canonical_of_smooth_base_change (hS : _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterIdealSmoothBaseChange.{u}) : _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterCanonical.{u} := by
  intro k _ _ p _ _ s j R W hW hdom 𝔞 _ _ hcan r 𝔡 h𝔡 m Y hY b₁ b₂
  have key : ∀ b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W, (_root_.Desingularization.FunctorialResolution.GoodSetups.traceCenterIdeal 𝔞 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) (W.ideal.ideal ⟨⊤, isAffineOpen_top W.variety.X⟩) 𝔡 m).map b.morphism.appTop.hom =
      _root_.Desingularization.FunctorialResolution.GoodSetups.traceCenterIdeal (𝔞.map b.morphism.appTop.hom) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R Y) (Y.ideal.ideal ⟨⊤, isAffineOpen_top Y.variety.X⟩)
        (fun D => (𝔡 D).map b.morphism.appTop.hom) m := by
    intro b
    rw [traceCenterIdeal_map hS hW hY b, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.singularLocusIdeal_map_eq _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.normalCrossings_smooth_pullback_iff k p s j R W Y hW hY b,
      input_ideal_top_map W Y hW hY b]
  rw [key b₁, key b₂, hcan Y hY b₁ b₂]
  congr 1
  funext D
  exact h𝔡 D Y hY b₁ b₂

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.traceCenter_canonical : _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterCanonical.{u} := _root_.Desingularization.FunctorialResolution.GoodSetups.traceCenter_canonical_of_smooth_base_change _root_.Desingularization.FunctorialResolution.GoodSetups.traceCenterIdeal_map_of_smooth

end

end Desingularization.FunctorialResolution.GoodSetups.Canonicity
