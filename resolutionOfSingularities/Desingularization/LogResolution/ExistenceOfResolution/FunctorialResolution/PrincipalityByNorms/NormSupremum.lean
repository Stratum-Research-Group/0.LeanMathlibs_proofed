import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.IdealComap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.IsNonarchimedeanNorm.NonarchimedeanNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.UntiltRingLocality
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceStalks.StalkIdealMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.NormSupremum
open AlgebraicGeometry CategoryTheory Topology
open scoped NNReal

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.isLUB_image_eq_sSup_map {R A : Type*} [CommRing R] [CommRing A] {nm : A → ℝ≥0} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.IsNonarchimedeanNorm nm) (ψ : R →+* A) (S : Ideal R) :
    IsLUB ((fun x => (nm (ψ x) : ℝ)) '' (S : Set R)) (sSup ((fun a => (nm a : ℝ)) '' (S.map ψ : Set A))) := by
  have hbdd : BddAbove ((fun a => (nm a : ℝ)) '' (S.map ψ : Set A)) :=
    ⟨1, by rintro _ ⟨a, -, rfl⟩; exact_mod_cast h.le_one a⟩
  have hne : ((fun a => (nm a : ℝ)) '' (S.map ψ : Set A)).Nonempty := ⟨_, 0, Ideal.zero_mem _, rfl⟩
  refine ⟨?_, fun b hb => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact le_csSup hbdd ⟨ψ x, Ideal.mem_map_of_mem ψ hx, rfl⟩
  · have hb0 : 0 ≤ b := by
      have := hb ⟨0, S.zero_mem, rfl⟩
      simpa [map_zero, h.map_zero] using this
    refine csSup_le hne ?_
    rintro _ ⟨a, ha, rfl⟩
    have := h.le_of_mem_span (S := ψ '' (S : Set R)) (B := ⟨b, hb0⟩) ?_ a ha
    · exact_mod_cast this
    · rintro _ ⟨x, hx, rfl⟩
      exact (show ((nm (ψ x) : ℝ)) ≤ b from hb ⟨x, hx, rfl⟩)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.normSupremumComparison : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.NormSupremumComparison.{u} := by
  intro Y V f I A _ _ ρ y h U hy nm hnm
  have hy0U : ρ.base (IsLocalRing.closedPoint A) ∈ U.1 := h.mem_open U.1.isOpen hy
  have hρ : Spec.map (Scheme.stalkClosedPointTo ρ) ≫ Y.fromSpecStalk _ = ρ :=
    Scheme.Spec_stalkClosedPointTo_fromSpecStalk ρ
  have hle : (⊤ : (Spec (CommRingCat.of A)).Opens) ≤ ρ ⁻¹ᵁ U.1 := by
    intro q _
    exact ((IsLocalRing.specializes_closedPoint q).map ρ.continuous).mem_open U.1.isOpen hy0U
  have hid := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.ideal_comap_of_le (I.comap f) ρ U ⟨⊤, isAffineOpen_top _⟩ hle
  have happ : ρ.appLE U.1 ⊤ hle = Y.presheaf.germ U.1 _ hy0U ≫ Scheme.stalkClosedPointTo ρ ≫
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv := by
    have key := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceStalks.appLE_specMap_fromSpecStalk _ (Scheme.stalkClosedPointTo ρ) U.1 hy0U (by rwa [hρ])
    convert key using 2; rw [hρ]
  have hspec : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (I.comap (ρ ≫ f)) = (((I.comap f).ideal U).map
      (Y.presheaf.germ U.1 _ hy0U ≫ Scheme.stalkClosedPointTo ρ).hom : Set A) := by
    have e1 : (I.comap f).comap ρ = _root_.Desingularization.Blowup.specIdealSheaf (((I.comap f).ideal U).map
        (Y.presheaf.germ U.1 _ hy0U ≫ Scheme.stalkClosedPointTo ρ).hom) := by
      apply Scheme.IdealSheafData.ext_of_isAffine
      rw [_root_.Desingularization.Blowup.specIdealSheaf_ideal_top, hid, happ, Ideal.map_map]
      rfl
    rw [Scheme.IdealSheafData.comap_comp, e1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.globalIdealOfSpec_idealSheafOfIdeal]
  rw [hspec]
  have hfun : (fun x : Γ(Y, U.1) => (nm ((Scheme.stalkClosedPointTo ρ).hom
      (Y.presheaf.stalkSpecializes h (Y.presheaf.germ U.1 y hy x))) : ℝ)) =
      fun x => (nm ((Y.presheaf.germ U.1 _ hy0U ≫ Scheme.stalkClosedPointTo ρ).hom x) : ℝ) := by
    funext x
    rw [← CategoryTheory.comp_apply (Y.presheaf.germ U.1 y hy), TopCat.Presheaf.germ_stalkSpecializes]
    rfl
  rw [hfun]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.isLUB_image_eq_sSup_map hnm _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.eq_specIdealSheaf_globalIdeal {R : Type u} [CommRing R] (K : (Spec (CommRingCat.of R)).IdealSheafData) :
    K = _root_.Desingularization.Blowup.specIdealSheaf (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom (K.ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen R))) := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [_root_.Desingularization.Blowup.specIdealSheaf_ideal_top]
  change K.ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen R) = Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
    (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom (K.ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen R)))
  have e : ∀ I : Ideal Γ(Spec (CommRingCat.of R), ⊤), Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
      (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom I) = I := by
    intro I
    rw [Ideal.map_map, ← CommRingCat.hom_comp, Iso.hom_inv_id, CommRingCat.hom_id, Ideal.map_id]
  exact (e _).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.idealNormEqSupremum {p : ℕ} [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.IdealNormEqSupremum.{u} p := by
  intro V χ J O _ _ _ Vp j hj
  set ξ := j (χ.C.equation p)
  set Kid := Ideal.map (Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).hom.hom
    ((J.comap χ.c).ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen _)) with hKid
  have hK := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.eq_specIdealSheaf_globalIdeal (J.comap χ.c)
  rw [← hKid] at hK
  let q : χ.S ⧸ Ideal.span {χ.C.equation p} →+* WittVector p O ⧸ Ideal.span {ξ} :=
    Ideal.quotientMap (Ideal.span {ξ}) j
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_comap.mpr (Ideal.subset_span rfl)))
  have hU : J.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j) = _root_.Desingularization.Blowup.specIdealSheaf (Kid.map q) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint, Scheme.IdealSheafData.comap_comp, hK, _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap]
  have hKset : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (J.comap χ.c) = (Kid : Set _) := by
    rw [hK, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.globalIdealOfSpec_idealSheafOfIdeal]
  rw [hU, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.globalIdealOfSpec_idealSheafOfIdeal]
  have hNo := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.isNonarchimedeanNorm_untiltNorm Vp hj.2
  have hL := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.isLUB_image_eq_sSup_map hNo q Kid
  rw [← hL.csSup_eq ⟨_, 0, Kid.zero_mem, rfl⟩]
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe]
  rw [hKset]
  have h1 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp ξ hj.2).1
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨Ideal.Quotient.mk _ s, hs, ?_⟩
    rw [show q (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (j s) from Ideal.quotientMap_mk, h1]
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨s, hx, ?_⟩
    rw [show q (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (j s) from Ideal.quotientMap_mk, h1]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.NormSupremum
