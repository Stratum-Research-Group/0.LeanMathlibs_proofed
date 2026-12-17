import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.EtaleAwayLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.GlobalSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.SubschemePoints
open AlgebraicGeometry CategoryTheory MvPolynomial

universe u

section

variable {p : ℕ} [Fact p.Prime] {R : ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.hom_ext_of_toGlobalSections_eq {T : Scheme.{u}} {f g : T ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.toGlobalSections f = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.toGlobalSections g) : f = g := by
  apply ext_of_isAffine
  ext x
  have key := congrArg (fun φ => φ ((Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R))).hom x)) h
  simpa [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.toGlobalSections] using key

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.toGlobalSections_spec_map {B : Type u} [CommRing B] (φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R →+* B) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.toGlobalSections (Spec.map (CommRingCat.ofHom φ)) = (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom.comp φ := by
  have key : (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R))).inv ≫ (Spec.map (CommRingCat.ofHom φ)).appTop =
      CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (CommRingCat.of B)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← Scheme.ΓSpecIso_naturality, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  exact congrArg CommRingCat.Hom.hom key

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.opens_ι_app_top_comp_topIso (X : Scheme.{u}) (U : X.Opens) :
    U.ι.appTop ≫ U.topIso.hom = X.presheaf.map (homOfLE le_top).op := by
  rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
  exact (X.presheaf.map_comp _ _).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.isoSpec_app_top_restrict_eq {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) {T : Scheme.{u}}
    (tm : T ⟶ U.toScheme) (x : Γ(X, ⊤)) :
    (tm ≫ hU.isoSpec.hom).appTop ((Scheme.ΓSpecIso Γ(X, U)).inv (X.presheaf.map (homOfLE le_top).op x)) =
      (tm ≫ U.ι).appTop x := by
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, IsAffineOpen.isoSpec_hom_appTop, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.opens_ι_app_top_comp_topIso]
  simp only [CommRingCat.comp_apply, Iso.inv_hom_id_apply, Iso.hom_inv_id_apply]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.ideal_le_primeIdealOf_subscheme_point {V : Scheme.{u}} [IsAffine V] (J : V.IdealSheafData) (z : J.subscheme) :
    J.ideal ⟨⊤, isAffineOpen_top V⟩ ≤
      ((isAffineOpen_top V).primeIdealOf ⟨J.subschemeι z, trivial⟩).asIdeal := by
  intro a ha
  letI := TopCat.Presheaf.algebra_section_stalk V.presheaf (⟨J.subschemeι z, trivial⟩ : (⊤ : V.Opens))
  haveI := (isAffineOpen_top V).isLocalization_stalk ⟨J.subschemeι z, trivial⟩
  rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff (V.presheaf.stalk (J.subschemeι z)) _ a,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have hu' := hu.map (J.subschemeι.stalkMap z).hom
  have h0 : J.subschemeι.app ⊤ a = 0 := by
    have hk : a ∈ RingHom.ker (J.subschemeι.app (⟨⊤, isAffineOpen_top V⟩ : V.affineOpens).1).hom := by
      rw [Scheme.IdealSheafData.ker_subschemeι_app]; exact ha
    exact hk
  have hg := congrArg (fun φ => φ a)
    (congrArg CommRingCat.Hom.hom (J.subschemeι.germ_stalkMap ⊤ z trivial))
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at hg
  change IsUnit ((J.subschemeι.stalkMap z).hom (V.presheaf.germ ⊤ (J.subschemeι z) trivial a)) at hu'
  rw [hg, h0, map_zero] at hu'
  exact not_isUnit_zero hu'

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.SubschemePoints
