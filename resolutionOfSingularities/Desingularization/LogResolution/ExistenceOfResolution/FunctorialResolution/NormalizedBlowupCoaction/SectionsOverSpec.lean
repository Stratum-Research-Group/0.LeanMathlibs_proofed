import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.AffinePreimages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.StandardWeights
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.UniquenessOfCoaction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupGenericIso.BoundaryFunctionIso
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.TorsorRingLifts
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.SectionsOverSpec
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.fromSpec_app_top_eq {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (x : Γ(X, ⊤)) :
    hU.fromSpec.appTop x = (Scheme.ΓSpecIso Γ(X, U)).inv (X.presheaf.map (homOfLE le_top).op x) := by
  have e0 : (Spec Γ(X, U)).presheaf.map (homOfLE (le_top : hU.fromSpec ⁻¹ᵁ ⊤ ≤ ⊤)).op = 𝟙 _ :=
    (Spec Γ(X, U)).presheaf.map_id _
  have e1 : hU.fromSpec.appTop =
      X.presheaf.map (homOfLE le_top).op ≫ (Scheme.ΓSpecIso Γ(X, U)).inv := by
    rw [Scheme.Hom.appTop, IsAffineOpen.fromSpec_app_of_le hU ⊤ le_top, e0]
    exact Category.comp_id (X.presheaf.map (homOfLE le_top).op ≫ (Scheme.ΓSpecIso Γ(X, U)).inv)
  rw [e1, CommRingCat.comp_apply]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.app_top_spec_map_fromSpec {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) {C : Type u} [CommRing C]
    (f : Γ(X, U) →+* C) (x : Γ(X, ⊤)) :
    (Spec.map (CommRingCat.ofHom f) ≫ hU.fromSpec).appTop x =
      (Scheme.ΓSpecIso (CommRingCat.of C)).inv (f (X.presheaf.map (homOfLE le_top).op x)) := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.fromSpec_app_top_eq]
  erw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.globalSections_spec_map_specGlobalSectionsIso_inv]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.ringHom_ext_of_pullback {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {q : Er.EE ⟶ E.EE} {t} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOf E Er q t)
    (U : E.EE.affineOpens) {C : Type u} [CommRing C] (f g : Γ(Er.EE, q ⁻¹ᵁ U.1) →+* C)
    (h1 : ∀ x, f (q.app U.1 x) = g (q.app U.1 x))
    (h2 : f (Er.EE.presheaf.map (homOfLE le_top).op Er.T') = g (Er.EE.presheaf.map (homOfLE le_top).op Er.T'))
    (h3 : f (Er.EE.presheaf.map (homOfLE le_top).op Er.w) = g (Er.EE.presheaf.map (homOfLE le_top).op Er.w)) :
    f = g := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.isAffineHom_of_isUpOf h
  have hA : IsAffineOpen (q ⁻¹ᵁ U.1) := U.2.preimage q
  have hq : (Spec.map (CommRingCat.ofHom f) ≫ hA.fromSpec) ≫ q =
      (Spec.map (CommRingCat.ofHom g) ≫ hA.fromSpec) ≫ q := by
    rw [Category.assoc, Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec q U.2 hA le_rfl,
      ← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
    congr 2
    ext x
    have := h1 x
    rw [Scheme.Hom.app_eq_appLE] at this
    exact this
  have ht : (Spec.map (CommRingCat.ofHom f) ≫ hA.fromSpec) ≫ t =
      (Spec.map (CommRingCat.ofHom g) ≫ hA.fromSpec) ≫ t := by
    have key : ∀ (φ : Γ(Er.EE, q ⁻¹ᵁ U.1) →+* C) (c : Γ(Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p)), ⊤)),
        ((Spec.map (CommRingCat.ofHom φ) ≫ hA.fromSpec) ≫ t).appTop c =
          (Scheme.ΓSpecIso (CommRingCat.of C)).inv
            (φ (Er.EE.presheaf.map (homOfLE le_top).op (t.appTop c))) := by
      intro φ c
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.app_top_spec_map_fromSpec]
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsor_hom_ext
    · rw [key f, key g, ← h.2.1, h2]
    · rw [key f, key g, ← h.2.2.1, h3]
  have hab := h.1.hom_ext hq ht
  have e := (cancel_mono hA.fromSpec).mp hab
  have e' := Spec.map_injective e
  ext x
  exact congrArg (fun φ => φ.hom x) e'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.app_surjective_of_isIso_restrict {X Y : Scheme.{u}} (f : X ⟶ Y) (O : Y.Opens) [IsIso (f ∣_ O)] (V : Y.Opens)
    (hV : V ≤ O) : Function.Surjective (f.app V) := by
  have key : ∀ V'' : O.toScheme.Opens, Function.Surjective (f.app (O.ι ''ᵁ V'')) := by
    intro V''
    have hb := ConcreteCategory.bijective_of_isIso ((f ∣_ O).app V'')
    rw [morphismRestrict_app] at hb
    have hh := ConcreteCategory.bijective_of_isIso
      (X.presheaf.map (eqToHom (image_morphismRestrict_preimage f O V'')).op)
    intro y
    obtain ⟨x, hx⟩ := hb.2 ((X.presheaf.map (eqToHom (image_morphismRestrict_preimage f O V'')).op) y)
    exact ⟨x, hh.1 hx⟩
  have e : O.ι ''ᵁ (O.ι ⁻¹ᵁ V) = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.mpr hV]
  have := key (O.ι ⁻¹ᵁ V)
  rw [e] at this
  exact this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.exists_tSection_pow_mul_eq_app_of_eq {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {q : Er.EE ⟶ E.EE} {t} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOf E Er q t)
    {Nu : Scheme.{u}} {ν : Nu ⟶ Er.I.subscheme} (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν ⊤) (F : Nu ⟶ Er.EE) (hF : F = ν ≫ Er.I.subschemeι)
    (U : E.EE.affineOpens) (b : Γ(Nu, F ⁻¹ᵁ (q ⁻¹ᵁ U.1))) : ∃ (n : ℕ) (a : Γ(Er.EE, q ⁻¹ᵁ U.1)),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.tSection Er F _ ^ n * b = F.app _ a := by
  have hAW := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.preimage_isAffineOpen h hN U
  rw [← hF] at hAW
  obtain ⟨hA, hW⟩ := hAW
  obtain ⟨τ, hτ⟩ : ∃ τ : Γ(Er.EE, q ⁻¹ᵁ U.1), τ = Er.EE.presheaf.map (homOfLE le_top).op Er.T' :=
    ⟨_, rfl⟩
  have hτF : F.app _ τ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.tSection Er F (F ⁻¹ᵁ (q ⁻¹ᵁ U.1)) := by rw [hτ]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.app_eq_tSection _
  let D : Er.EE.Opens := Er.EE.basicOpen τ
  have hD : IsAffineOpen D := hA.basicOpen τ
  have := hA.isLocalization_basicOpen τ
  have := hW.isLocalization_basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.tSection Er F (F ⁻¹ᵁ (q ⁻¹ᵁ U.1)))
  let O := Er.I.subscheme.basicOpen (Er.I.subschemeι.appTop Er.T')
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupGenericIso.isIso_restrict_basicOpen_boundaryFunction (Er := Er) hN
  have hιD : Er.I.subschemeι ⁻¹ᵁ D ≤ O := by
    show Er.I.subschemeι ⁻¹ᵁ Er.EE.basicOpen τ ≤ _
    rw [Scheme.preimage_basicOpen, hτ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.app_presheaf_map, Scheme.basicOpen_res]
    exact inf_le_right
  have hsurj : Function.Surjective (F.app D) := by
    subst hF
    intro y
    obtain ⟨x1, hx1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.app_surjective_of_isIso_restrict ν O _ hιD y
    obtain ⟨x0, hx0⟩ := Er.I.subschemeι_app_surjective ⟨D, hD⟩ x1
    refine ⟨x0, ?_⟩
    have e := ConcreteCategory.congr_hom (Scheme.Hom.comp_app ν Er.I.subschemeι D) x0
    refine e.trans ?_
    erw [CommRingCat.comp_apply, hx0, hx1]
  have hDle : D ≤ q ⁻¹ᵁ U.1 := Er.EE.basicOpen_le τ
  have hFD : F ⁻¹ᵁ D = Nu.basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.tSection Er F (F ⁻¹ᵁ (q ⁻¹ᵁ U.1))) := by
    show F ⁻¹ᵁ Er.EE.basicOpen τ = _
    rw [Scheme.preimage_basicOpen, hτF]
  have hFDle : F ⁻¹ᵁ D ≤ F ⁻¹ᵁ (q ⁻¹ᵁ U.1) := F.preimage_mono hDle
  obtain ⟨x, hx⟩ := hsurj (Nu.presheaf.map (homOfLE hFDle).op b)
  obtain ⟨⟨a', ⟨_, k, rfl⟩⟩, ha'⟩ := IsLocalization.mk'_surjective (Submonoid.powers τ) x
  simp only at ha'
  have hxa : x * algebraMap _ Γ(Er.EE, D) τ ^ k = algebraMap _ Γ(Er.EE, D) a' := by
    have := IsLocalization.mk'_spec Γ(Er.EE, D) a' (⟨τ ^ k, k, rfl⟩ : Submonoid.powers τ)
    rw [map_pow] at this
    rw [← ha']
    exact this
  have e1 := congrArg (F.app D) hxa
  rw [map_mul, map_pow, hx] at e1
  have ealg : ∀ y, F.app D (algebraMap _ Γ(Er.EE, D) y) =
      Nu.presheaf.map (homOfLE hFDle).op (F.app _ y) :=
    fun y => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.app_presheaf_map F hDle y
  rw [ealg, ealg, hτF, ← map_pow, ← map_mul, ← sub_eq_zero, ← map_sub] at e1
  have e2 : algebraMap Γ(Nu, F ⁻¹ᵁ (q ⁻¹ᵁ U.1)) Γ(Nu, Nu.basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.tSection Er F (F ⁻¹ᵁ (q ⁻¹ᵁ U.1))))
      (b * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.tSection Er F _ ^ k - F.app _ a') = 0 := by
    have := congrArg (Nu.presheaf.map (homOfLE hFD.ge).op) e1
    rw [map_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.presheaf_map_map_apply] at this
    exact this
  obtain ⟨⟨_, j, rfl⟩, hj⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.tSection Er F (F ⁻¹ᵁ (q ⁻¹ᵁ U.1)))) _ _).mp e2
  refine ⟨j + k, τ ^ j * a', ?_⟩
  simp only at hj
  rw [map_mul, map_pow, hτF, pow_add]
  linear_combination hj

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.exists_tSection_pow_mul_eq_app {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {q : Er.EE ⟶ E.EE} {t} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOf E Er q t)
    {Nu : Scheme.{u}} {ν : Nu ⟶ Er.I.subscheme} (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν ⊤) (U : E.EE.affineOpens)
    (b : Γ(Nu, (ν ≫ Er.I.subschemeι) ⁻¹ᵁ (q ⁻¹ᵁ U.1))) : ∃ (n : ℕ) (a : Γ(Er.EE, q ⁻¹ᵁ U.1)),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.tSection Er (ν ≫ Er.I.subschemeι) _ ^ n * b = (ν ≫ Er.I.subschemeι).app _ a :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.exists_tSection_pow_mul_eq_app_of_eq h hN _ rfl U b

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.SectionsOverSpec
