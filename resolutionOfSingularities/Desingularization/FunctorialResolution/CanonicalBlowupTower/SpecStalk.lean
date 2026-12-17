import Desingularization.FunctorialResolution.CanonicalBlowupTower.SideBaseChange
import Desingularization.FunctorialResolution.NormalizedBlowupComposition.ProperSupport
import Desingularization.FunctorialResolution.SpecStalkMap.Flatness
import Desingularization.FunctorialResolution.AffineOpenRestriction.OpenVarieties
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.Functorial

universe u

namespace Desingularization.FunctorialResolution.CanonicalBlowupTower

open Desingularization.FunctorialResolution Desingularization.FunctorialResolution.Ingredients Desingularization.FunctorialResolution.LocalBlowupTower

variable {k : Type u} [Field k] {j : ℕ}

theorem gammaSpecIso_inv_comp_isoSpec (X : Scheme.{u}) [IsAffine X] :
    (Scheme.ΓSpecIso (CommRingCat.of Γ(X, ⊤))).inv ≫ X.isoSpec.hom.appTop = 𝟙 _ := by
  rw [Scheme.isoSpec_hom, Scheme.toSpecΓ_appTop]
  exact (Scheme.ΓSpecIso Γ(X, ⊤)).inv_hom_id

theorem spec_ideal_comap_isoSpec (X : Scheme.{u}) [IsAffine X] (I : Ideal Γ(X, ⊤)) :
    (specIdealSheafOfIdeal I).comap X.isoSpec.hom = Scheme.IdealSheafData.ofIdealTop I := by
  unfold specIdealSheafOfIdeal
  rw [Scheme.IdealSheafData.comap_ofIdealTop, Ideal.map_map, ← CommRingCat.hom_comp,
    gammaSpecIso_inv_comp_isoSpec, CommRingCat.hom_id, Ideal.map_id]

private theorem map_mem_nonZeroDivisors_of_flat {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
    (hφ : φ.Flat) {a : A} (ha : a ∈ nonZeroDivisors A) : φ a ∈ nonZeroDivisors B := by
  letI := φ.toAlgebra
  haveI : Module.Flat A B := hφ
  have hreg : IsSMulRegular B a := Module.Flat.isSMulRegular_of_nonZeroDivisors ha
  have key : ∀ x : B, φ a * x = 0 → x = 0 := by
    intro x hx
    apply hreg
    simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_zero]
    exact hx
  rw [mem_nonZeroDivisors_iff]
  exact ⟨key, fun x hx => key x (by rw [mul_comm]; exact hx)⟩

theorem app_top_mem_nonZeroDivisors_of_smooth {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] (f : X ⟶ Y) [Smooth f]
    {a : Γ(Y, ⊤)} (ha : a ∈ nonZeroDivisors Γ(Y, ⊤)) : f.appTop.hom a ∈ nonZeroDivisors Γ(X, ⊤) := by
  have hf : Flat f := inferInstance
  exact map_mem_nonZeroDivisors_of_flat _ (HasRingHomProperty.appTop @Flat f hf) ha

theorem isUnit_fromSpecStalk_app_top {V : Scheme.{u}} (v : V) (s : Γ(V, ⊤))
    (hs : IsUnit ((V.presheaf.germ ⊤ v trivial).hom s)) : IsUnit ((V.fromSpecStalk v).appTop.hom s) := by
  rw [Scheme.fromSpecStalk_appTop]
  simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  exact (hs.map _).map _

theorem isUnit_germ_of_notMem {V : Scheme.{u}} [IsAffine V] (v : V) (s : Γ(V, ⊤))
    (hs : s ∉ ((isAffineOpen_top V).primeIdealOf ⟨v, trivial⟩).asIdeal) :
    IsUnit ((V.presheaf.germ ⊤ v trivial).hom s) := by
  have h1 : (isAffineOpen_top V).primeIdealOf ⟨v, trivial⟩ ∈
      (TopologicalSpace.Opens.map (isAffineOpen_top V).fromSpec.base).obj (V.basicOpen s) := by
    rw [IsAffineOpen.fromSpec_preimage_basicOpen]
    exact hs
  have h2 : (isAffineOpen_top V).fromSpec ((isAffineOpen_top V).primeIdealOf ⟨v, trivial⟩) ∈
      V.basicOpen s := h1
  rw [IsAffineOpen.fromSpec_primeIdealOf] at h2
  exact (V.mem_basicOpen s v trivial).mp h2

theorem isUnit_fromSpecStalkOfMem_app_top {Y : Scheme.{u}} (U : Y.Opens) [IsAffine U] (y : Y) (hy : y ∈ U)
    (s : Γ(U, ⊤)) (hs : s ∉ ((isAffineOpen_top U).primeIdealOf ⟨⟨y, hy⟩, trivial⟩).asIdeal) :
    IsUnit ((U.fromSpecStalkOfMem y hy).appTop.hom s) := by
  have h := isUnit_fromSpecStalk_app_top (V := (U : Scheme.{u})) ⟨y, hy⟩ s
    (isUnit_germ_of_notMem (V := (U : Scheme.{u})) ⟨y, hy⟩ s hs)
  rw [Scheme.Opens.fromSpecStalkOfMem, Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
  exact h.map _

set_option backward.isDefEq.respectTransparency false in
theorem flat_fromSpecStalkOfMem {Y : Scheme.{u}} (U : Y.Opens) (y : Y) (hy : y ∈ U) :
    Flat (U.fromSpecStalkOfMem y hy) := by
  have := SpecStalkMap.flat_fromSpecStalk (U : Scheme.{u}) ⟨y, hy⟩
  rw [Scheme.Opens.fromSpecStalkOfMem]
  infer_instance

theorem flat_localization_map (R : FunctorialBlowupTower k j) {Y W : Desingularization.Functorial.Variety k} (a : SmoothMorphism Y W) (y : Y.scheme) (w : W.scheme) (ha : a.f y = w) :
    Flat (R.localSchemeMapOfEq a y w ha) := by
  subst ha
  have hout := localization_map_isPullback R a y (a.f y) rfl
  have hright : IsPullback (locToTower R W (a.f y)) (R.localSchemeToSpecStalk W (a.f y))
      ((R.T W).toBase j) (W.scheme.fromSpecStalk (a.f y)) := IsPullback.of_hasPullback _ _
  have hbot : Y.scheme.fromSpecStalk y ≫ a.f =
      Spec.map (a.f.stalkMap y) ≫ W.scheme.fromSpecStalk (a.f y) :=
    (Scheme.SpecMap_stalkMap_fromSpecStalk a.f).symm
  have hsq : R.localSchemeMapOfEq a y (a.f y) rfl ≫ R.localSchemeToSpecStalk W (a.f y) =
      R.localSchemeToSpecStalk Y y ≫ Spec.map (a.f.stalkMap y) := by
    show R.localSchemeMap a y ≫ _ = _
    exact pullback.lift_snd _ _ _
  rw [hbot] at hout
  have hleft := IsPullback.of_right hout hsq hright
  have hflat : Flat (Spec.map (a.f.stalkMap y)) := by
    haveI : Smooth a.f := a.smooth
    exact Flat.SpecMap_iff.mpr (Flat.stalkMap a.f y)
  haveI := Flat.isStableUnderBaseChange
  exact MorphismProperty.of_isPullback hleft.flip hflat

theorem flat_locToTower (R : FunctorialBlowupTower k j) (W : Desingularization.Functorial.Variety k) (w : W.scheme) : Flat (locToTower R W w) := by
  have := SpecStalkMap.flat_fromSpecStalk W.scheme w
  exact Flat.instFstScheme _ _

theorem localizedPushforwardIdeal_eq (R : FunctorialBlowupTower k j) (W : Desingularization.Functorial.Variety k) (w : W.scheme) {Nj : Scheme.{u}} (ν : Nj ⟶ (R.T W).stage j) [IsFinite ν]
    (K2 : Nj.IdealSheafData) (s : ℕ) :
    localizedPushforwardIdeal R W w ν K2 s = ((((Scheme.IdealSheafData.ofIdealTop (singularLocusIdeal R W)).comap (ν ≫ (R.T W).toBase j)) ^ s * K2).map
      ν).comap (locToTower R W w) := by
  have hpb : IsPullback (pullbackToNormalization R W w ν) (pullbackToLocalization R W w ν) ν
      (locToTower R W w) := IsPullback.of_hasPullback _ _
  haveI := flat_locToTower R W w
  rw [NormalizedTower.map_comap_of_flat hpb]
  unfold localizedPushforwardIdeal
  congr 1
  rw [Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.comap_pow]
  congr 2
  simp only [extendToLocalization, locToVariety, ← Scheme.IdealSheafData.comap_comp]
  congr 1
  show pullback.snd _ _ ≫ R.localSchemeToSpecStalk W w ≫ W.scheme.fromSpecStalk w =
    pullback.fst _ _ ≫ ν ≫ (R.T W).toBase j
  rw [pullback.condition_assoc]
  congr 1
  exact pullback.condition.symm

theorem isProper_of_comp_isNormalizedBlowup {S X N : Scheme.{u}} [IsLocallyNoetherian S] (ρ : X ⟶ N) (q : N ⟶ S) [IsSeparated q]
    {I : S.IdealSheafData} (h : IsNormalizedBlowup (ρ ≫ q) I) : IsProper ρ := by
  haveI := NormalizedBlowupComposition.isProper_of_isNormalizedBlowup h
  exact IsProper.of_comp ρ q

theorem comap_canonical_ideal_eq {W Y : Desingularization.Functorial.Variety k} (hW : IsAffine W.scheme) (𝔠 : Ideal Γ(W.scheme, ⊤))
    (h𝔠 : ∀ Y : Desingularization.Functorial.Variety k, IsAffine Y.scheme → ∀ b₁ b₂ : SmoothMorphism Y W, 𝔠.map b₁.f.appTop.hom = 𝔠.map b₂.f.appTop.hom)
    (y : Y.scheme) (a b : SmoothMorphism Y W) :
    (Scheme.IdealSheafData.ofIdealTop 𝔠).comap (Y.scheme.fromSpecStalk y ≫ a.f) =
      (Scheme.IdealSheafData.ofIdealTop 𝔠).comap (Y.scheme.fromSpecStalk y ≫ b.f) := by
  obtain ⟨U, hU, hyU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (show y ∈ (⊤ : Y.scheme.Opens) from trivial)
  haveI : IsAffine U := hU
  haveI := hW
  have e := h𝔠 (AffineOpenRestriction.openVariety Y U)
    (AffineOpenRestriction.instIsAffineOpenVariety Y U)
    (AffineOpenRestriction.openSmoothMorphism U a) (AffineOpenRestriction.openSmoothMorphism U b)
  have e' : Ideal.map (U.ι ≫ a.f).appTop.hom 𝔠 = Ideal.map (U.ι ≫ b.f).appTop.hom 𝔠 := e
  rw [← Scheme.Opens.fromSpecStalkOfMem_ι U y hyU, Category.assoc, Category.assoc,
    Scheme.IdealSheafData.comap_comp _ _ (U.ι ≫ a.f), Scheme.IdealSheafData.comap_comp _ _ (U.ι ≫ b.f),
    Scheme.IdealSheafData.comap_ofIdealTop 𝔠 (U.ι ≫ a.f),
    Scheme.IdealSheafData.comap_ofIdealTop 𝔠 (U.ι ≫ b.f), e']

private theorem isNoetherianRing_stalk_of_isLocallyNoetherian {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    (y : Y) : IsNoetherianRing (Y.presheaf.stalk y) := by
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (show y ∈ (⊤ : Y.Opens) from trivial)
  haveI : IsNoetherianRing Γ(Y, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  letI : Algebra Γ(Y, U) (Y.presheaf.stalk y) := (Y.presheaf.germ U y hyU).hom.toAlgebra
  haveI := hU.isLocalization_stalk ⟨y, hyU⟩
  exact IsLocalization.isNoetherianRing (hU.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl _ inferInstance

theorem isLocallyNoetherian_spec_stalk {Y : Scheme.{u}} [IsLocallyNoetherian Y] (y : Y) :
    IsLocallyNoetherian (Spec (Y.presheaf.stalk y)) := by
  haveI := isNoetherianRing_stalk_of_isLocallyNoetherian y
  infer_instance

theorem isReduced_spec_stalk {Y : Scheme.{u}} [IsReduced Y] (y : Y) : IsReduced (Spec (Y.presheaf.stalk y)) := by
  infer_instance

end Desingularization.FunctorialResolution.CanonicalBlowupTower
