import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.EtaleAwayLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.FormallyEtaleLocalizationLift
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.GlobalSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRingMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.SubschemePoints
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.EtaleOpenExtension
open AlgebraicGeometry CategoryTheory MvPolynomial

universe u

section

variable {p : ℕ} [Fact p.Prime] {R : ℕ}

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.exists_etale_open_extending_unramified (V Y : Scheme.{u}) [IsAffine V] (e : Y ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R) [IsOpenImmersion e]
    (g : V ⟶ Y) [Etale g] (J : V.IdealSheafData) (β : J.subscheme ⟶ Y) [FormallyUnramified β]
    (hT : (β ≫ e).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0) = (J.subschemeι ≫ g ≫ e).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0))
    (hu : (β ≫ e).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 1) = (J.subschemeι ≫ g ≫ e).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 1))
    (z : J.subscheme) :
    ∃ (W1 : V.Opens) (h1 : W1.toScheme ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R), J.subschemeι z ∈ W1 ∧ Etale h1 ∧
      (∀ k, h1.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R k) = (W1.ι ≫ g ≫ e).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R k)) ∧
      ∀ (T0 : Scheme.{u}) (tm : T0 ⟶ W1.toScheme) (kT : T0 ⟶ J.subscheme),
        tm ≫ W1.ι = kT ≫ J.subschemeι → tm ≫ h1 = kT ≫ β ≫ e := by
  classical
  have hV : IsAffineOpen (⊤ : V.Opens) := isAffineOpen_top V
  haveI : IsAffine J.subscheme := isAffine_of_isAffineHom J.subschemeι
  let ψa : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R →+* Γ(V, ⊤) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.toGlobalSections (g ≫ e)
  have hψ : ψa.Etale := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.etale_toGlobalSections (g ≫ e)
  let Jt : Ideal Γ(V, ⊤) := J.ideal ⟨⊤, hV⟩
  let πZ : Γ(V, ⊤) →+* Γ(J.subscheme, ⊤) := J.subschemeι.appTop.hom
  have hπs : Function.Surjective πZ := J.subschemeι_app_surjective ⟨⊤, hV⟩
  have hker : RingHom.ker πZ = Jt := J.ker_subschemeι_app ⟨⊤, hV⟩
  let eZ : (Γ(V, ⊤) ⧸ Jt) ≃+* Γ(J.subscheme, ⊤) :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hπs)
  have heZ : ∀ x, eZ (Ideal.Quotient.mk Jt x) = πZ x := fun x => rfl
  let β0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R →+* Γ(V, ⊤) ⧸ Jt :=
    (eZ.symm : Γ(J.subscheme, ⊤) →+* _).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.toGlobalSections (β ≫ e))
  haveI : FormallyUnramified e := by have : Etale e := inferInstance; infer_instance
  haveI : FormallyUnramified (β ≫ e) := MorphismProperty.comp_mem @FormallyUnramified β e ‹_› ‹_›
  have hβ0 : β0.FormallyUnramified := by
    have := RingHom.FormallyUnramified.respectsIso.1 (R := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R) (S := Γ(J.subscheme, ⊤))
      (T := Γ(V, ⊤) ⧸ Jt) _ eZ.symm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.formallyUnramified_toGlobalSections (β ≫ e))
    exact this
  have hcoord : ∀ k, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.toGlobalSections (β ≫ e) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingGen (Sum.inr k)) = πZ (ψa (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingGen (Sum.inr k))) := by
    intro k
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.toGlobalSections_coord]
    have : (J.subschemeι ≫ g ≫ e).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R k) = πZ (ψa (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingGen (Sum.inr k))) := by
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.toGlobalSections_coord, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.toGlobalSections_comp]; rfl
    rw [← this]
    fin_cases k
    · exact hT
    · exact hu
  have hβT : ∀ k, β0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingGen (Sum.inr k)) = Ideal.Quotient.mk Jt (ψa (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingGen (Sum.inr k))) := fun k => by
    change eZ.symm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.toGlobalSections (β ≫ e) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingGen (Sum.inr k))) = _
    rw [hcoord, RingEquiv.symm_apply_eq, heZ]
  set x := J.subschemeι z with hx
  set q := ((isAffineOpen_top V).primeIdealOf ⟨x, trivial⟩).asIdeal with hq
  have hJq : Jt ≤ q := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.ideal_le_primeIdealOf_subscheme_point J z
  obtain ⟨f, a, b, χ, hf, ha, hb, hχ, hχX, hχT⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.exists_formallyEtale_localization_lift ψa hψ Jt q hJq β0 hβ0 hβT
  obtain ⟨t, ht, hbt, hmain⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.exists_away_etale_of_formallyEtale_localization ψa hψ q f a b hb χ hχ hχX hχT
  let W1 : V.Opens := V.basicOpen t
  have hW1 : IsAffineOpen W1 := hV.basicOpen t
  have hxW1 : x ∈ W1 := by
    change x ∈ V.basicOpen t
    rw [Scheme.mem_basicOpen V t x trivial, ← IsLocalRing.notMem_maximalIdeal]
    letI := TopCat.Presheaf.algebra_section_stalk V.presheaf (⟨x, trivial⟩ : (⊤ : V.Opens))
    haveI := hV.isLocalization_stalk ⟨x, trivial⟩
    exact fun h => ht ((IsLocalization.AtPrime.to_map_mem_maximal_iff (V.presheaf.stalk x) q t).mp h)
  haveI : IsLocalization.Away t Γ(V, W1) := hV.isLocalization_basicOpen t
  have htu : IsUnit (algebraMap Γ(V, ⊤) Γ(V, W1) t) := IsLocalization.Away.algebraMap_isUnit t
  have hbB : ∀ i, IsUnit (algebraMap Γ(V, ⊤) Γ(V, W1) (b i)) := fun i =>
    isUnit_of_dvd_unit (map_dvd _ (hbt i)) htu
  let φB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R →+* Γ(V, W1) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingMap (algebraMap Γ(V, ⊤) Γ(V, W1)) ψa
    (fun i => algebraMap _ Γ(V, W1) (f i) + algebraMap _ Γ(V, W1) (a i) * ↑(hbB i).unit⁻¹)
  have hφBX : ∀ i, φB (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingGen (Sum.inl i)) * algebraMap _ Γ(V, W1) (b i) =
      algebraMap _ Γ(V, W1) (f i) * algebraMap _ Γ(V, W1) (b i) + algebraMap _ Γ(V, W1) (a i) :=
    fun i => by
      simp only [φB, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingMap_inl, add_mul, mul_assoc]
      rw [show (↑(hbB i).unit⁻¹ : Γ(V, W1)) * algebraMap _ Γ(V, W1) (b i) = 1 from
        (hbB i).val_inv_mul, mul_one]
  have hφB : φB.Etale := hmain Γ(V, W1) φB hφBX (fun k => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingMap_inr _ _ _ k)
  let h1 : W1.toScheme ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R := hW1.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φB)
  haveI : Etale (Spec.map (CommRingCat.ofHom φB)) := HasRingHomProperty.Spec_iff.mpr hφB
  have hres : ∀ (T0 : Scheme.{u}) (tm : T0 ⟶ W1.toScheme) (j : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.toGlobalSections (tm ≫ h1) j =
        (tm ≫ hW1.isoSpec.hom).appTop ((Scheme.ΓSpecIso Γ(V, W1)).inv (φB j)) := by
    intro T0 tm j
    simp only [h1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.toGlobalSections_comp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.toGlobalSections_spec_map, RingHom.comp_apply, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply]
  have hkey : ∀ (T0 : Scheme.{u}) (tm : T0 ⟶ W1.toScheme) (y : Γ(V, ⊤)),
      (tm ≫ hW1.isoSpec.hom).appTop ((Scheme.ΓSpecIso Γ(V, W1)).inv (algebraMap _ Γ(V, W1) y)) =
        (tm ≫ W1.ι).appTop y := fun T0 tm y => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.isoSpec_app_top_restrict_eq hW1 tm y
  have hZ : ∀ (T0 : Scheme.{u}) (kT : T0 ⟶ J.subscheme) (y : Γ(V, ⊤)),
      (kT ≫ J.subschemeι).appTop y = kT.appTop (πZ y) := fun T0 kT y => by
    rw [Scheme.Hom.comp_appTop]; rfl
  have hfZ : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.toGlobalSections (β ≫ e) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingGen (Sum.inl i)) = πZ (f i) := fun i => by
    have := hf i
    change _ = eZ.symm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.toGlobalSections (β ≫ e) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingGen (Sum.inl i))) at this
    rw [eq_comm, RingEquiv.symm_apply_eq, heZ] at this
    exact this
  have haZ : ∀ i, πZ (a i) = 0 := fun i => by
    have : a i ∈ RingHom.ker πZ := by rw [hker]; exact ha i
    exact this
  refine ⟨W1, h1, hxW1, inferInstance, fun k => ?_, fun T0 tm kT htm => ?_⟩
  · rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.toGlobalSections_coord, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.toGlobalSections_coord, ← Category.id_comp h1, hres, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingMap_inr, hkey,
      Category.id_comp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.toGlobalSections_comp]
    rfl
  · apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.hom_ext_of_toGlobalSections_eq
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRing_ringHom_ext
    rintro (i | k)
    · rw [hres, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.toGlobalSections_comp, RingHom.comp_apply, hfZ]
      simp only [φB, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingMap_inl, map_add, map_mul, hkey, htm, hZ, haZ, map_zero, zero_mul,
        add_zero]
    · rw [hres, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.toGlobalSections_comp, RingHom.comp_apply, hcoord, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingMap_inr, hkey, htm, hZ]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.EtaleOpenExtension
