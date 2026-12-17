import Desingularization.FunctorialResolution.CartierIdealsNearPoint.PrincipalNeighborhoods
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalCenterChoices
import Desingularization.HironakaResolution.Schemes.IdealSheafData
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsStalkIso.NormalCrossingsStalkIso
open AlgebraicGeometry CategoryTheory Opposite
open scoped nonZeroDivisors

universe u

section

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsStalkIso.isUnit_stalkSpecializes_stalkMap_iff {X W : Scheme.{u}} (f : W ⟶ X) (x' w : W) (hx' : x' ⤳ w) (hy : f x' ⤳ f w)
    (a : X.presheaf.stalk (f w)) :
    IsUnit (X.presheaf.stalkSpecializes hy a) ↔ IsUnit (W.presheaf.stalkSpecializes hx' (f.stalkMap w a)) := by
  rw [← Scheme.Hom.stalkSpecializes_stalkMap_apply f x' w hx' a]
  exact (isUnit_map_iff (f.stalkMap x').hom _).symm

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsStalkIso.ringEquiv_mem_nonZeroDivisors {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) (a : R) (ha : a ∈ R⁰) : e a ∈ S⁰ := by
  rw [mem_nonZeroDivisors_iff_right] at ha ⊢
  intro x hx
  have h1 : e.symm x * a = 0 := by
    apply e.injective
    rw [map_mul, e.apply_symm_apply, hx, map_zero]
  have h2 := ha _ h1
  rw [← e.apply_symm_apply x, h2, map_zero]

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsStalkIso.stalkMap_germ_apply {X W : Scheme.{u}} (f : W ⟶ X) (U : X.Opens) (V : W.Opens) (e : V ≤ f ⁻¹ᵁ U) (w : W)
    (hw : w ∈ V) (r : Γ(X, U)) :
    f.stalkMap w (X.presheaf.germ U (f w) (show f w ∈ U from e hw) r) = W.presheaf.germ V w hw (f.appLE U V e r) := by
  rw [Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.appLE, CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply]

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsStalkIso.ideal_map_germ_map_stalkMap {X W : Scheme.{u}} (f : W ⟶ X) (U : X.Opens) (V : W.Opens) (e : V ≤ f ⁻¹ᵁ U) (w : W)
    (hw : w ∈ V) (J : Ideal Γ(X, U)) :
    (J.map (X.presheaf.germ U (f w) (show f w ∈ U from e hw)).hom).map (f.stalkMap w).hom =
      (J.map (f.appLE U V e).hom).map (W.presheaf.germ V w hw).hom := by
  rw [Ideal.map_map, Ideal.map_map]
  congr 1
  ext r
  exact _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsStalkIso.stalkMap_germ_apply f U V e w hw r

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsStalkIso.normalCrossings_iff_of_isIso_stalkMap : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsStalkInvariant.{u} := by
  intro X W _ _ f w hiso ι B I
  let e : X.presheaf.stalk (f w) ≃+* W.presheaf.stalk w := (asIso (f.stalkMap w)).commRingCatIsoToRingEquiv
  have he : ∀ a, e a = f.stalkMap w a := fun _ => rfl
  constructor
  · rintro ⟨hreg, m, z, hspan, hdim, ⟨σ, hσ, hcol⟩, ⟨V0, g0, hwV0, hg0, hV0⟩, hsupp⟩
    have : IsRegularLocalRing (X.presheaf.stalk (f w)) := IsRegularLocalRing.of_ringEquiv e.symm
    refine ⟨this, m, fun i => e.symm (z i), ?_, ?_, ⟨σ, hσ, ?_⟩, ?_, ?_⟩
    · rw [Set.range_comp' e.symm z, ← Ideal.map_span, hspan]
      exact IsLocalRing.map_ringEquiv_maximalIdeal e.symm
    · rw [ringKrullDim_eq_of_ringEquiv e]; exact hdim
    · intro n y hy
      obtain ⟨x', hx', rfl⟩ := _root_.Desingularization.FunctorialResolution.CartierIdealsNearPoint.exists_generization_lift_of_isIso_stalkMap f w y hy
      rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsStalkIso.isUnit_stalkSpecializes_stalkMap_iff f x' w hx' hy, ← he, e.apply_symm_apply]
      exact hcol n x' hx'
    · obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
        X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f w)) isOpen_univ
      obtain ⟨r, hrle, hwr⟩ := V0.2.exists_basicOpen_le (⟨w, hxU⟩ : (f ⁻¹ᵁ U : W.Opens)) hwV0
      obtain ⟨H1, H2⟩ := _root_.Desingularization.FunctorialResolution.CartierIdealsNearPoint.ideal_affineBasicOpen_eq_span_singleton (I.comap f) V0 g0 hg0 hV0 r
      have hmap : (I.comap f).ideal (W.affineBasicOpen r) = (I.ideal ⟨U, hU⟩).map (f.appLE U (W.basicOpen r) hrle).hom :=
        _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE I f ⟨U, hU⟩ (W.affineBasicOpen r) hrle
      have key := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsStalkIso.ideal_map_germ_map_stalkMap f U (W.basicOpen r) hrle w hwr (I.ideal ⟨U, hU⟩)
      rw [← hmap, H1, Ideal.map_span, Set.image_singleton] at key
      set γ := W.presheaf.germ (W.basicOpen r) w hwr (W.presheaf.map (homOfLE (W.basicOpen_le r)).op g0)
      have hγ : γ ∈ (W.presheaf.stalk w)⁰ := _root_.Desingularization.FunctorialResolution.CartierIdealsNearPoint.germ_mem_nonZeroDivisors (W.affineBasicOpen r) w hwr _ H2
      have key' : (I.ideal ⟨U, hU⟩).map (X.presheaf.germ U (f w) (hrle hwr)).hom = Ideal.span {e.symm γ} := by
        rw [← Ideal.map_of_equiv (I := (I.ideal ⟨U, hU⟩).map (X.presheaf.germ U (f w) (hrle hwr)).hom) e]
        change Ideal.map (e.symm : W.presheaf.stalk w →+* X.presheaf.stalk (f w))
          ((Ideal.map (X.presheaf.germ U (f w) (hrle hwr)).hom (I.ideal ⟨U, hU⟩)).map (f.stalkMap w).hom) = _
        rw [key, Ideal.map_span, Set.image_singleton]
        rfl
      exact _root_.Desingularization.FunctorialResolution.CartierIdealsNearPoint.exists_affine_nbhd_principal_of_stalk I ⟨U, hU⟩ (f w) (hrle hwr) (e.symm γ) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsStalkIso.ringEquiv_mem_nonZeroDivisors e.symm γ hγ) key'
    · intro y hy hyI
      obtain ⟨x', hx', rfl⟩ := _root_.Desingularization.FunctorialResolution.CartierIdealsNearPoint.exists_generization_lift_of_isIso_stalkMap f w y hy
      exact hsupp x' hx' (by rw [Scheme.IdealSheafData.support_comap]; exact hyI)
  · rintro ⟨hreg, m, z, hspan, hdim, ⟨σ, hσ, hcol⟩, ⟨U0, g0, hxU0, hg0, hU0⟩, hsupp⟩
    have : IsRegularLocalRing (W.presheaf.stalk w) := IsRegularLocalRing.of_ringEquiv e
    refine ⟨this, m, fun i => e (z i), ?_, ?_, ⟨σ, hσ, ?_⟩, ?_, ?_⟩
    · rw [Set.range_comp' e z, ← Ideal.map_span, hspan]
      exact IsLocalRing.map_ringEquiv_maximalIdeal e
    · rw [← ringKrullDim_eq_of_ringEquiv e]; exact hdim
    · intro n x' hx'
      have hy : f x' ⤳ f w := f.base.hom.map_specializes hx'
      change f x' ∈ B n.1 ↔ ¬IsUnit (W.presheaf.stalkSpecializes hx' (e (z (σ n))))
      rw [he, ← _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsStalkIso.isUnit_stalkSpecializes_stalkMap_iff f x' w hx' hy]
      exact hcol n (f x') hy
    · obtain ⟨_, ⟨V, hV, rfl⟩, hwV, hVU⟩ :=
        W.isBasis_affineOpens.exists_subset_of_mem_open (show w ∈ f ⁻¹ᵁ U0.1 from hxU0) (f ⁻¹ᵁ U0.1).2
      have hle : V ≤ f ⁻¹ᵁ U0.1 := hVU
      have hmap : (I.comap f).ideal ⟨V, hV⟩ = (I.ideal U0).map (f.appLE U0.1 V hle).hom :=
        _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE I f U0 ⟨V, hV⟩ hle
      have key := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsStalkIso.ideal_map_germ_map_stalkMap f U0.1 V hle w hwV (I.ideal U0)
      rw [← hmap, hU0, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton] at key
      refine _root_.Desingularization.FunctorialResolution.CartierIdealsNearPoint.exists_affine_nbhd_principal_of_stalk (I.comap f) ⟨V, hV⟩ w hwV _ ?_ key.symm
      exact _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsStalkIso.ringEquiv_mem_nonZeroDivisors e _ (_root_.Desingularization.FunctorialResolution.CartierIdealsNearPoint.germ_mem_nonZeroDivisors U0 (f w) (hle hwV) g0 hg0)
    · intro x' hx' hxI
      have hy : f x' ⤳ f w := f.base.hom.map_specializes hx'
      rw [Scheme.IdealSheafData.support_comap] at hxI
      exact hsupp (f x') hy hxI

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsStalkIso.NormalCrossingsStalkIso
