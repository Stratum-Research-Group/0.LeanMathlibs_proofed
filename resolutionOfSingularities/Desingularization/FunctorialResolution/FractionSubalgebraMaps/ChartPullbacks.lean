import Desingularization.FunctorialResolution.AffineChartStalk
import Desingularization.FunctorialResolution.FractionSubalgebraMaps.ChartHomUniqueness
import Desingularization.FunctorialResolution.FractionSubalgebraMaps.NonZeroDivisors
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.LocalBlowupTower.SpecStalkPullback
import Desingularization.FunctorialResolution.LocalBlowupTower.Specialization
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.Defs
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.SupportOfSingularIdeal
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalCentersOfChains
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.FractionSubalgebraMaps.ChartPullbacks
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.exists_generization_lift {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) [IsIso (f.stalkMap x)] (y' : Y) (h : y' ⤳ f x) :
    ∃ x' : X, x' ⤳ x ∧ f x' = y' := by
  have hy : y' ∈ Set.range (Y.fromSpecStalk (f x)) := by rw [Scheme.range_fromSpecStalk]; exact h
  obtain ⟨q, rfl⟩ := hy
  have hs : Function.Surjective (Spec.map (f.stalkMap x)) :=
    (Scheme.Hom.homeomorph (Spec.map (f.stalkMap x))).surjective
  obtain ⟨q', rfl⟩ := hs q
  refine ⟨X.fromSpecStalk x q', ?_, ?_⟩
  · have : X.fromSpecStalk x q' ∈ Set.range (X.fromSpecStalk x) := ⟨q', rfl⟩
    rwa [Scheme.range_fromSpecStalk] at this
  · rw [← Scheme.Hom.comp_apply, ← Scheme.SpecMap_stalkMap_fromSpecStalk, Scheme.Hom.comp_apply]

variable {k : Type u} [Field k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) {Nj Z : Scheme.{u}}
  (ν : Nj ⟶ (R.tower W).Y j) (σ : Z ⟶ Nj)

theorem _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.chartPullback_isPullback : IsPullback (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ) (pullback.snd σ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν) ≫ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackSnd R W w ν ≫ R.localStageToSpecStalk W w)
    (σ ≫ ν ≫ (R.tower W).p j) (W.variety.X.fromSpecStalk w) := by
  have hsq : IsPullback (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageProj R W w) (R.localStageToSpecStalk W w) ((R.tower W).p j) (W.variety.X.fromSpecStalk w) :=
    IsPullback.of_hasPullback _ _
  have hsqN : IsPullback (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackSnd R W w ν) ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageProj R W w) := IsPullback.of_hasPullback _ _
  have hsqZ : IsPullback (pullback.fst σ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν)) (pullback.snd σ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν)) σ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν) :=
    IsPullback.of_hasPullback _ _
  exact hsqZ.paste_vert (hsqN.paste_vert hsq)

theorem _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.isIso_stalkMap_chartPullbackFst (x : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ) : IsIso ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ).stalkMap x) :=
  _root_.Desingularization.FunctorialResolution.LocalBlowupTower.isIso_stalkMap_of_isPullback_specStalk w _ _ _ (_root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.chartPullback_isPullback R W w ν σ) x

theorem _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.image_specializes_point (x : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ) : (σ ≫ ν ≫ (R.tower W).p j) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ x) ⤳ w :=
  _root_.Desingularization.FunctorialResolution.LocalBlowupTower.specializes_of_isPullback_specStalk w _ _ _ (_root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.chartPullback_isPullback R W w ν σ) x

theorem _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.chartPullbackToLocalStage_comp_toStage : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackToLocalStage R W w ν σ ≫ R.localStageToStage W w = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ ≫ σ ≫ ν := by
  have h1 : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackSnd R W w ν ≫ R.localStageToStage W w = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν ≫ ν := (pullback.condition (f := ν) (g := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageProj R W w)).symm
  have h2 : pullback.snd σ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν) ≫ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ ≫ σ := (pullback.condition).symm
  simp only [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackToLocalStage, Category.assoc, h1]
  rw [← Category.assoc, h2, Category.assoc]

theorem _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.chartPullbackToLocalStage_comp_toVariety : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackToLocalStage R W w ν σ ≫ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageToVariety R W w = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ ≫ σ ≫ ν ≫ (R.tower W).p j := by
  have h : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageToVariety R W w = R.localStageToStage W w ≫ (R.tower W).p j := (pullback.condition).symm
  rw [h, ← Category.assoc, _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.chartPullbackToLocalStage_comp_toStage, Category.assoc, Category.assoc]

theorem _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.isoSpec_inv_mem_support_iff {X : Scheme.{u}} [IsAffine X] (I : Ideal Γ(X, ⊤)) (P : Spec Γ(X, ⊤)) :
    X.isoSpec.inv P ∈ (Scheme.IdealSheafData.ofIdealTop I).support ↔ I ≤ (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum P).asIdeal := by
  rw [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_ofIdealTop]
  change P ∈ X.isoSpec.inv ⁻¹' X.zeroLocus (U := ⊤) (I : Set Γ(X, ⊤)) ↔ _
  rw [Scheme.isoSpec_inv_preimage_zeroLocus]
  exact (PrimeSpectrum.mem_zeroLocus (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum P) (I : Set Γ(X, ⊤))).trans Iff.rfl

section

variable [IsAffine W.variety.X] {m : ℕ} {Cn : ℕ → Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤))}
  (e : ∀ i, i < m → (Spec (CommRingCat.of (Cn i)) ⟶ Z))

theorem _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.exists_stalkEquiv_localization (i : ℕ) (hi : i < m) [IsOpenImmersion (e i hi)]
    (hov : e i hi ≫ σ ≫ ν ≫ (R.tower W).p j =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(W.variety.X, ⊤) (Cn i))) ≫ W.variety.X.isoSpec.inv)
    (x : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ) (Q : Spec (CommRingCat.of (Cn i))) (hQ : (e i hi) Q = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ x) :
    ∃ ψ : Localization.AtPrime (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal ≃+* (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ).presheaf.stalk x,
      ∀ a : Γ(W.variety.X, ⊤), ψ (algebraMap (CommRingCat.of (Cn i)) (Localization.AtPrime (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal)
          (algebraMap Γ(W.variety.X, ⊤) (Cn i) a)) =
        ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ ≫ σ ≫ ν ≫ (R.tower W).p j).appTop ≫ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ).presheaf.germ ⊤ x trivial).hom a := by
  have hz : ∀ z, (e i hi) Q = z → ∃ ψ : Localization.AtPrime (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal ≃+* Z.presheaf.stalk z,
      ∀ a : Γ(W.variety.X, ⊤), ψ (algebraMap (CommRingCat.of (Cn i)) (Localization.AtPrime (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal)
          (algebraMap Γ(W.variety.X, ⊤) (Cn i) a)) =
        ((σ ≫ ν ≫ (R.tower W).p j).appTop ≫ Z.presheaf.germ ⊤ z trivial).hom a := by
    rintro z rfl
    have := _root_.Desingularization.FunctorialResolution.LocalBlowupTower.exists_stalk_equiv_of_chart _root_.Desingularization.FunctorialResolution.affineChart_stalk (e i hi) (σ ≫ ν ≫ (R.tower W).p j) _ hov Q
    simp only [CommRingCat.hom_ofHom] at this
    exact this
  refine (hz _ hQ).elim fun ψ0 h0 => ?_
  haveI := _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.isIso_stalkMap_chartPullbackFst R W w ν σ x
  refine ⟨ψ0.trans (asIso ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ).stalkMap x)).commRingCatIsoToRingEquiv, fun a => ?_⟩
  have h := _root_.Desingularization.FunctorialResolution.LocalBlowupTower.app_top_germ_comp (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ) (σ ≫ ν ≫ (R.tower W).p j) x
  refine Eq.trans ?_ (congrArg (fun f => CommRingCat.Hom.hom f a) h).symm
  rewrite [RingEquiv.trans_apply, h0 a, ← Category.assoc, CommRingCat.hom_comp, RingHom.comp_apply]
  rfl

theorem _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.stalkEquiv_mem_nonZeroDivisors (i : ℕ) (Q : Spec (CommRingCat.of (Cn i))) {B : Type*} [CommRing B]
    (ψ : Localization.AtPrime (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal ≃+* B) (a : Γ(W.variety.X, ⊤)) (ha : a ∈ nonZeroDivisors Γ(W.variety.X, ⊤)) :
    ψ (algebraMap (Cn i) _ (algebraMap Γ(W.variety.X, ⊤) (Cn i) a)) ∈ nonZeroDivisors B :=
  _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.ringEquiv_mem_nonZeroDivisors ψ (_root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.algebraMap_mem_nonZeroDivisors_localization (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal.primeCompl (_root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.algebraMap_mem_nonZeroDivisors_subalgebra (Cn i) ha))

theorem _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.chartPullback_image_eq (i : ℕ) (hi : i < m)
    (hov : e i hi ≫ σ ≫ ν ≫ (R.tower W).p j =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(W.variety.X, ⊤) (Cn i))) ≫ W.variety.X.isoSpec.inv)
    (x : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ) (Q : Spec (CommRingCat.of (Cn i))) (hQ : (e i hi) Q = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ x) :
    (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ ≫ σ ≫ ν ≫ (R.tower W).p j) x =
      W.variety.X.isoSpec.inv (Spec.map (CommRingCat.ofHom (algebraMap Γ(W.variety.X, ⊤) (Cn i))) Q) := by
  rw [← Scheme.Hom.comp_apply (Spec.map _), ← hov]
  simp only [Scheme.Hom.comp_apply, hQ]

theorem _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.comap_chart_prime_le (i : ℕ) (hi : i < m)
    (hov : e i hi ≫ σ ≫ ν ≫ (R.tower W).p j =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(W.variety.X, ⊤) (Cn i))) ≫ W.variety.X.isoSpec.inv)
    (x : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ) (Q : Spec (CommRingCat.of (Cn i))) (hQ : (e i hi) Q = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ x) :
    (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal.comap (algebraMap Γ(W.variety.X, ⊤) (Cn i)) ≤ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W inferInstance w).asIdeal := by
  have h := _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.image_specializes_point R W w ν σ x
  rw [← Scheme.Hom.comp_apply, _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.chartPullback_image_eq R W w ν σ e i hi hov x Q hQ] at h
  exact _root_.Desingularization.FunctorialResolution.LocalBlowupTower.comap_le_of_specializes (CommRingCat.ofHom (algebraMap Γ(W.variety.X, ⊤) (Cn i))) (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q) w h

theorem _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.mem_center_support_iff (hcl : IsClosed (R.unresolvedLocus W)) (hw : R.IsGenericUnresolvedPoint W w) (J : (R.localStage W w).IdealSheafData)
    (hJs : (J.support : Set (R.localStage W w)) = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.closedFiber R W w) (i : ℕ) (hi : i < m)
    (hov : e i hi ≫ σ ≫ ν ≫ (R.tower W).p j =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(W.variety.X, ⊤) (Cn i))) ≫ W.variety.X.isoSpec.inv)
    (x : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ) (Q : Spec (CommRingCat.of (Cn i))) (hQ : (e i hi) Q = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ x) :
    _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackToLocalStage R W w ν σ x ∈ J.support ↔ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W).map (algebraMap Γ(W.variety.X, ⊤) (Cn i)) ≤ (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal := by
  have hpt : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageToVariety R W w (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackToLocalStage R W w ν σ x) =
      W.variety.X.isoSpec.inv (Spec.map (CommRingCat.ofHom (algebraMap Γ(W.variety.X, ⊤) (Cn i))) Q) := by
    rw [← Scheme.Hom.comp_apply, _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.chartPullbackToLocalStage_comp_toVariety]; exact _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.chartPullback_image_eq R W w ν σ e i hi hov x Q hQ
  have hS : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageToVariety R W w (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackToLocalStage R W w ν σ x) ∈ (Scheme.IdealSheafData.ofIdealTop (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W)).support ↔
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W).map (algebraMap Γ(W.variety.X, ⊤) (Cn i)) ≤ (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal := by
    rw [hpt, _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.isoSpec_inv_mem_support_iff, Ideal.map_le_iff_le_comap]
    exact Iff.rfl
  rw [← SetLike.mem_coe, hJs]
  change R.localStageToSpecStalk W w (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackToLocalStage R W w ν σ x) = IsLocalRing.closedPoint _ ↔ _
  constructor
  · intro h
    rw [← hS]
    have : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageToVariety R W w (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackToLocalStage R W w ν σ x) = w := by
      change W.variety.X.fromSpecStalk w (R.localStageToSpecStalk W w (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackToLocalStage R W w ν σ x)) = w
      rw [h, Scheme.fromSpecStalk_closedPoint]
    rw [this, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.mem_support_singularIdeal_iff R W hcl]
    exact hw.1
  · intro h
    exact _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.eq_closedPoint_of_mem_support R W hcl w hw _ (hS.2 h)

theorem _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.mem_color_iff (i : ℕ) (hi : i < m)
    (hov : e i hi ≫ σ ≫ ν ≫ (R.tower W).p j =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(W.variety.X, ⊤) (Cn i))) ≫ W.variety.X.isoSpec.inv)
    (x : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ) (Q : Spec (CommRingCat.of (Cn i))) (hQ : (e i hi) Q = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ x) (m' : ℕ) :
    R.localStageToStage W w (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackToLocalStage R W w ν σ x) ∈ ((R.tower W).B j m' : Set ((R.tower W).Y j)) ↔ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.colorVanishingIdeal.{u} k s j R W (Cn i) m' ≤ (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal := by
  have hpt : R.localStageToStage W w (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackToLocalStage R W w ν σ x) = (e i hi ≫ σ ≫ ν) Q := by
    rw [← Scheme.Hom.comp_apply, _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.chartPullbackToLocalStage_comp_toStage]
    simp only [Scheme.Hom.comp_apply, hQ]
  have hφ : (e i hi ≫ σ ≫ ν) ≫ (R.tower W).p j ≫ W.variety.X.toSpecΓ =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(W.variety.X, ⊤) (Cn i))) := by
    rw [show (e i hi ≫ σ ≫ ν) ≫ (R.tower W).p j ≫ W.variety.X.toSpecΓ =
      (e i hi ≫ σ ≫ ν ≫ (R.tower W).p j) ≫ W.variety.X.toSpecΓ by simp only [Category.assoc], hov, Category.assoc,
      ← Scheme.isoSpec_hom, Iso.inv_hom_id, Category.comp_id]
  have hex : ∃ φ : Spec (CommRingCat.of (Cn i)) ⟶ (R.tower W).Y j, φ ≫ (R.tower W).p j ≫ W.variety.X.toSpecΓ =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(W.variety.X, ⊤) (Cn i))) := ⟨_, hφ⟩
  have huniq : Classical.choose hex = e i hi ≫ σ ≫ ν :=
    _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.chartHom_unique R W (Cn i) _ _ (Classical.choose_spec hex) hφ
  have hcI : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.colorVanishingIdeal.{u} k s j R W (Cn i) m' =
      PrimeSpectrum.vanishingIdeal (show Set (PrimeSpectrum (Cn i)) from
        ⇑(Classical.choose hex) ⁻¹' (R.tower W).B j m') := dif_pos hex
  obtain ⟨G, -, -, hRg⟩ := R.tower_admissible W
  have hBc : IsClosed ((R.tower W).B j m') := (hRg j).2.2.2.2.2.2.2.1 m'
  have hcl : IsClosed (show Set (PrimeSpectrum (Cn i)) from ⇑(Classical.choose hex) ⁻¹' (R.tower W).B j m') :=
    hBc.preimage (Classical.choose hex).continuous
  rw [hcI, show ∀ I : Ideal (Cn i), I ≤ (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal ↔ _root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q ∈ PrimeSpectrum.zeroLocus (I : Set (Cn i))
    from fun I => (PrimeSpectrum.mem_zeroLocus _ _).symm, PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,
    hcl.closure_eq, hpt]
  change _ ↔ (Classical.choose hex) Q ∈ (R.tower W).B j m'
  rw [huniq]

end

end

end Desingularization.FunctorialResolution.FractionSubalgebraMaps.ChartPullbacks
