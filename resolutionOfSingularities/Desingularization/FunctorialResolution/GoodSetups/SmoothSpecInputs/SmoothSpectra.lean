import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.PositiveCharacteristic.IrreducibleComponentsPullback.InputSmoothPullback
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.SingularLocusIdealCanonical
import Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsSmoothPullback
import Desingularization.FunctorialResolution.PositiveCharacteristic.SmoothBaseChange.GlobalCenterSmoothPullback
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.SetupOverBase.SpecVariety
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.GoodSetups.SmoothSpecInputs.SmoothSpectra
open AlgebraicGeometry CategoryTheory

universe u

section

section

variable {k : Type u} [Field k]

noncomputable def _root_.Desingularization.FunctorialResolution.GoodSetups.SmoothSpecInputs.specVariety (B : Type u) [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [IsReduced B] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety k where
  X := Spec (CommRingCat.of B)
  s := Spec.map (CommRingCat.ofHom (algebraMap k B))
  reduced := inferInstance
  separated := inferInstance
  lft := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  qc := inferInstance

instance _root_.Desingularization.FunctorialResolution.GoodSetups.SmoothSpecInputs.instIsAffineSpecVariety (B : Type u) [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [IsReduced B] :
    IsAffine (_root_.Desingularization.FunctorialResolution.GoodSetups.SmoothSpecInputs.specVariety (k := k) B).X := by
  unfold _root_.Desingularization.FunctorialResolution.GoodSetups.SmoothSpecInputs.specVariety; infer_instance

noncomputable def _root_.Desingularization.FunctorialResolution.GoodSetups.SmoothSpecInputs.specMorphism {s : ℕ} (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) [IsAffine W.variety.X] (B : Type u) [CommRing B] [Algebra k B]
    [Algebra.FiniteType k B] [IsReduced B] (φ : Γ(W.variety.X, ⊤) →+* B) : (_root_.Desingularization.FunctorialResolution.GoodSetups.SmoothSpecInputs.specVariety (k := k) B).X ⟶ W.variety.X :=
  Spec.map (CommRingCat.ofHom φ) ≫ W.variety.X.isoSpec.inv

section

variable {s : ℕ} (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) [IsAffine W.variety.X] (B : Type u) [CommRing B] [Algebra k B]
    [Algebra.FiniteType k B] [IsReduced B]

private lemma smooth_specMorphism (φ : Γ(W.variety.X, ⊤) →+* B) (hφ : φ.Smooth) : Smooth (_root_.Desingularization.FunctorialResolution.GoodSetups.SmoothSpecInputs.specMorphism W B φ) := by
  have h1 : Smooth (Spec.map (CommRingCat.ofHom φ)) := HasRingHomProperty.Spec_iff.mpr hφ
  exact MorphismProperty.comp_mem _ _ _ h1 (inferInstance : Smooth W.variety.X.isoSpec.inv)

private lemma specMorphism_app_top (φ : Γ(W.variety.X, ⊤) →+* B) :
    (_root_.Desingularization.FunctorialResolution.GoodSetups.SmoothSpecInputs.specMorphism W B φ).appTop = CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (CommRingCat.of B)).inv := by
  show (Spec.map (CommRingCat.ofHom φ) ≫ W.variety.X.isoSpec.inv).appTop = _
  rw [Scheme.Hom.comp_appTop, _root_.Desingularization.FunctorialResolution.SetupOverBase.isoSpec_inv_globalSections_eq, Scheme.ΓSpecIso_inv_naturality]
  rfl

attribute [local instance] _root_.Desingularization.FunctorialResolution.GoodSetups.globalSectionsAlgebra

private lemma specMorphism_comp_structure (f : Γ(W.variety.X, ⊤) →ₐ[k] B) :
    _root_.Desingularization.FunctorialResolution.GoodSetups.SmoothSpecInputs.specMorphism W B (f : Γ(W.variety.X, ⊤) →+* B) ≫ W.variety.s = (_root_.Desingularization.FunctorialResolution.GoodSetups.SmoothSpecInputs.specVariety (k := k) B).s := by
  show (Spec.map (CommRingCat.ofHom (f : Γ(W.variety.X, ⊤) →+* B)) ≫ W.variety.X.isoSpec.inv) ≫ W.variety.s =
    Spec.map (CommRingCat.ofHom (algebraMap k B))
  rw [Category.assoc, ← Scheme.isoSpec_inv_naturality, Scheme.isoSpec_Spec_inv, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext x
  exact f.commutes x

noncomputable def _root_.Desingularization.FunctorialResolution.GoodSetups.SmoothSpecInputs.smoothAlgebraInput (p : ℕ) [PerfectField k] [Fact p.Prime] [CharP k p] (f : Γ(W.variety.X, ⊤) →ₐ[k] B)
    (hf : (f : Γ(W.variety.X, ⊤) →+* B).Smooth) : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s where
  variety := _root_.Desingularization.FunctorialResolution.GoodSetups.SmoothSpecInputs.specVariety B
  boundary n := _root_.Desingularization.FunctorialResolution.GoodSetups.SmoothSpecInputs.specMorphism W B (f : Γ(W.variety.X, ⊤) →+* B) ⁻¹' W.boundary n
  ideal := W.ideal.comap (_root_.Desingularization.FunctorialResolution.GoodSetups.SmoothSpecInputs.specMorphism W B (f : Γ(W.variety.X, ⊤) →+* B))
  admissible := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.input_smooth_pullback _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.normalCrossings_smooth_pullback_iff k p s W.variety (_root_.Desingularization.FunctorialResolution.GoodSetups.SmoothSpecInputs.specVariety B) (_root_.Desingularization.FunctorialResolution.GoodSetups.SmoothSpecInputs.specMorphism W B (f : Γ(W.variety.X, ⊤) →+* B))
    (smooth_specMorphism W B _ hf) (specMorphism_comp_structure W B f) W.boundary W.ideal W.admissible

noncomputable def _root_.Desingularization.FunctorialResolution.GoodSetups.SmoothSpecInputs.smoothAlgebraInputHom (p : ℕ) [PerfectField k] [Fact p.Prime] [CharP k p] (f : Γ(W.variety.X, ⊤) →ₐ[k] B)
    (hf : (f : Γ(W.variety.X, ⊤) →+* B).Smooth) : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom (_root_.Desingularization.FunctorialResolution.GoodSetups.SmoothSpecInputs.smoothAlgebraInput W B p f hf) W where
  morphism := _root_.Desingularization.FunctorialResolution.GoodSetups.SmoothSpecInputs.specMorphism W B (f : Γ(W.variety.X, ⊤) →+* B)
  smooth := smooth_specMorphism W B _ hf
  comp_structureMorphism := specMorphism_comp_structure W B f
  boundary_eq_preimage _ := rfl
  ideal_eq_comap := rfl

noncomputable def _root_.Desingularization.FunctorialResolution.GoodSetups.SmoothSpecInputs.smoothAlgebraInputSectionsEquiv (p : ℕ) [PerfectField k] [Fact p.Prime] [CharP k p] (f : Γ(W.variety.X, ⊤) →ₐ[k] B)
    (hf : (f : Γ(W.variety.X, ⊤) →+* B).Smooth) : B ≃ₐ[k] Γ((_root_.Desingularization.FunctorialResolution.GoodSetups.SmoothSpecInputs.smoothAlgebraInput W B p f hf).variety.X, ⊤) :=
  AlgEquiv.ofRingEquiv (f := (Scheme.ΓSpecIso (CommRingCat.of B)).commRingCatIsoToRingEquiv.symm) (fun x => by
    show (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom (algebraMap k B x) =
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (Spec.map (CommRingCat.ofHom (algebraMap k B))).appTop).hom x
    rw [← Scheme.ΓSpecIso_inv_naturality]
    rfl)

end

end

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.exists_input_of_smooth_algebra : _root_.Desingularization.FunctorialResolution.GoodSetups.SmoothBaseChangeRealizedGeometrically.{u} := by
  intro k _ _ p _ _ s j R W hW w hgen hIS B _ _ _ _ f hf hP hc
  haveI := hW
  have hW' : IsAffine (_root_.Desingularization.FunctorialResolution.GoodSetups.SmoothSpecInputs.smoothAlgebraInput W B p f hf).variety.X := by show IsAffine (Spec (CommRingCat.of B)); infer_instance
  let b := _root_.Desingularization.FunctorialResolution.GoodSetups.SmoothSpecInputs.smoothAlgebraInputHom W B p f hf
  let φ : Γ(W.variety.X, ⊤) →+* B := f
  let P : (_root_.Desingularization.FunctorialResolution.GoodSetups.SmoothSpecInputs.smoothAlgebraInput W B p f hf).variety.X := (⟨_, hP⟩ : PrimeSpectrum B)
  have hmap : ∀ y : (_root_.Desingularization.FunctorialResolution.GoodSetups.SmoothSpecInputs.smoothAlgebraInput W B p f hf).variety.X,
      b.morphism y = W.variety.X.isoSpec.inv (PrimeSpectrum.comap φ y) := fun y => rfl
  have hinv : W.variety.X.isoSpec.inv (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W hW w) = w := by
    have := (isAffineOpen_top W.variety.X).fromSpec_primeIdealOf ⟨w, trivial⟩
    rw [IsAffineOpen.fromSpec_top] at this
    exact this
  have hb : b.morphism P = w := by
    rw [hmap]
    have : PrimeSpectrum.comap φ P = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W hW w := by
      ext1
      show ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W).map φ).comap φ = _
      exact hc.trans hIS
    rw [this]
    exact hinv
  have hfib : ∀ y : (_root_.Desingularization.FunctorialResolution.GoodSetups.SmoothSpecInputs.smoothAlgebraInput W B p f hf).variety.X, b.morphism y = w →
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W).map φ ≤ (show PrimeSpectrum B from y).asIdeal := by
    intro y hy
    rw [hmap, ← hinv] at hy
    have h2 := _root_.Desingularization.FunctorialResolution.SetupOverBase.isoSpec_inv_injective W.variety.X hy
    rw [Ideal.map_le_iff_le_comap, hIS]
    have h3 : (PrimeSpectrum.comap φ y).asIdeal = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W hW w).asIdeal :=
      congrArg PrimeSpectrum.asIdeal h2
    rw [← h3]
    exact le_refl _
  have hS : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W).map b.morphism.appTop.hom = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R (_root_.Desingularization.FunctorialResolution.GoodSetups.SmoothSpecInputs.smoothAlgebraInput W B p f hf) :=
    _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.singularLocusIdeal_map_eq _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.normalCrossings_smooth_pullback_iff k p s j R W (_root_.Desingularization.FunctorialResolution.GoodSetups.SmoothSpecInputs.smoothAlgebraInput W B p f hf) hW hW' b
  let e := (Scheme.ΓSpecIso (CommRingCat.of B)).commRingCatIsoToRingEquiv
  have happ : ∀ x, b.morphism.appTop.hom x = e.symm (φ x) := by
    intro x
    show (_root_.Desingularization.FunctorialResolution.GoodSetups.SmoothSpecInputs.specMorphism W B φ).appTop.hom x = _
    rw [specMorphism_app_top]
    rfl
  refine ⟨_root_.Desingularization.FunctorialResolution.GoodSetups.SmoothSpecInputs.smoothAlgebraInput W B p f hf, hW', b, P, _root_.Desingularization.FunctorialResolution.GoodSetups.SmoothSpecInputs.smoothAlgebraInputSectionsEquiv W B p f hf, hb, happ, ?_, ?_, hS.symm⟩
  · refine (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.SmoothBaseChange.isGenericSingular_iff R _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.normalCrossings_smooth_pullback_iff b P).mpr ⟨by rw [hb]; exact hgen, fun y hy hsp => ?_⟩
    rw [hb] at hy
    have h1 : (show PrimeSpectrum B from y) ≤ (show PrimeSpectrum B from P) :=
      (PrimeSpectrum.le_iff_specializes (show PrimeSpectrum B from y) (show PrimeSpectrum B from P)).mpr hsp
    exact PrimeSpectrum.ext (le_antisymm h1 (hfib y hy))
  · rw [← hS]
    ext g
    exact (_root_.Desingularization.FunctorialResolution.SetupOverBase.mem_map_iff_of_equiv_comp (D := Γ((_root_.Desingularization.FunctorialResolution.GoodSetups.SmoothSpecInputs.smoothAlgebraInput W B p f hf).variety.X, ⊤)) φ e (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) _ happ g).trans
      (_root_.Desingularization.FunctorialResolution.SetupOverBase.mem_primeIdealOf_top_iff (CommRingCat.of B) P g).symm

end

end Desingularization.FunctorialResolution.GoodSetups.SmoothSpecInputs.SmoothSpectra
