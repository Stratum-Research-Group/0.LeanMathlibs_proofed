import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.StalkIdealConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.IdealComap
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.StalkIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.StalkIdealSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceStalks.StalkIdealMaps
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceStalks.appLE_specMap_fromSpecStalk {X : Scheme.{u}} (x : X) {R : CommRingCat.{u}}
    (φ : X.presheaf.stalk x ⟶ R) (U : X.Opens) (hxU : x ∈ U)
    (hle : (⊤ : (Spec R).Opens) ≤ (Spec.map φ ≫ X.fromSpecStalk x) ⁻¹ᵁ U) :
    (Spec.map φ ≫ X.fromSpecStalk x).appLE U ⊤ hle =
      X.presheaf.germ U x hxU ≫ φ ≫ (Scheme.ΓSpecIso R).inv := by
  rw [Scheme.Hom.comp_appLE, Scheme.fromSpecStalk_app hxU]
  simp only [Category.assoc]
  have hle' : (⊤ : (Spec R).Opens) ≤ Spec.map φ ⁻¹ᵁ (X.fromSpecStalk x ⁻¹ᵁ U) := hle
  have key := Scheme.Hom.map_appLE (Spec.map φ) (U := X.fromSpecStalk x ⁻¹ᵁ U) (V := ⊤) hle'
    (homOfLE (le_top : X.fromSpecStalk x ⁻¹ᵁ U ≤ ⊤)).op
  rw [Scheme.ΓSpecIso_inv_naturality, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
  erw [key]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceStalks.map_stalkIdeal_eq_of_comap_eq {X : Scheme.{u}} (x : X) {R : CommRingCat.{u}}
    (φ : X.presheaf.stalk x ⟶ R) (I J : X.IdealSheafData)
    (h : I.comap (Spec.map φ ≫ X.fromSpecStalk x) = J.comap (Spec.map φ ≫ X.fromSpecStalk x)) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal I x).map φ.hom = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal J x).map φ.hom := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hle : (⊤ : (Spec R).Opens) ≤ (Spec.map φ ≫ X.fromSpecStalk x) ⁻¹ᵁ U := by
    intro p _
    have hp : (Spec.map φ ≫ X.fromSpecStalk x) p ∈ Set.range (X.fromSpecStalk x) :=
      ⟨Spec.map φ p, (Scheme.Hom.comp_apply _ _ _).symm⟩
    rw [Scheme.range_fromSpecStalk] at hp
    exact hp.mem_open U.isOpen hxU
  have e := congrArg (fun K : (Spec R).IdealSheafData => K.ideal ⟨⊤, isAffineOpen_top _⟩) h
  simp only at e
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.ideal_comap_of_le I _ ⟨U, hU⟩ ⟨⊤, isAffineOpen_top _⟩ hle,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.ideal_comap_of_le J _ ⟨U, hU⟩ ⟨⊤, isAffineOpen_top _⟩ hle,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceStalks.appLE_specMap_fromSpecStalk x φ U hxU hle] at e
  have e3 : ∀ K : Ideal Γ(X, U), Ideal.map (Scheme.ΓSpecIso R).hom.hom
      (Ideal.map (X.presheaf.germ U x hxU ≫ φ ≫ (Scheme.ΓSpecIso R).inv).hom K) =
      Ideal.map φ.hom (Ideal.map (X.presheaf.germ U x hxU).hom K) := by
    intro K
    rw [Ideal.map_map, Ideal.map_map, ← CommRingCat.hom_comp, ← CommRingCat.hom_comp]
    simp
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal_eq_map_germ I ⟨U, hU⟩ x hxU, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal_eq_map_germ J ⟨U, hU⟩ x hxU, ← e3, ← e3, e]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceStalks.StalkIdealMaps
