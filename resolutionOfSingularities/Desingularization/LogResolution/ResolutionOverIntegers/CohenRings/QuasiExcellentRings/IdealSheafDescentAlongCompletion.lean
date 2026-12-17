import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.AffineHomIdealMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompletionDescentProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.IdealSheafDescentResolution
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompletionTensorIdealMap
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupProperties
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.LocalResolutionDescent
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.RegularFlatClosedFiber
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.CotangentImage
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.LocalResolutionPropertyOfCompletion

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

set_option backward.isDefEq.respectTransparency.types false in
instance instIsAffineHomPullbackFstCompletion {S' : Scheme.{u}} (b : S' ⟶ Spec (CommRingCat.of A)) :
    IsAffineHom (pullback.fst b (specMap A (LocalCompletion A))) :=
  MorphismProperty.pullback_fst _ _ inferInstance

theorem ΓSpecIso_inv_comp_app_fst_eq_snd {S' : Scheme.{u}} (b : S' ⟶ Spec (CommRingCat.of A)) (U : S'.Opens) :
    (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ b.appLE ⊤ U le_top ≫
        (pullback.fst b (specMap A (LocalCompletion A))).app U =
      CommRingCat.ofHom (algebraMap A (LocalCompletion A)) ≫ (Scheme.ΓSpecIso (CommRingCat.of (LocalCompletion A))).inv ≫
        (pullback.snd b (specMap A (LocalCompletion A))).appLE ⊤ (pullback.fst b (specMap A (LocalCompletion A)) ⁻¹ᵁ U)
          le_top := by
  rw [Scheme.ΓSpecIso_inv_naturality_assoc]
  congr 1
  rw [Scheme.Hom.app_eq_appLE]
  erw [Scheme.Hom.appLE_comp_appLE]
  rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
  erw [Scheme.Hom.appLE_comp_appLE]
  congr 1
  exact pullback.condition

theorem isPushout_sections_completion {S' : Scheme.{u}} (b : S' ⟶ Spec (CommRingCat.of A)) (U : S'.affineOpens) :
    IsPushout (b.appLE ⊤ U.1 le_top) ((specMap A (LocalCompletion A)).appLE ⊤ ⊤ le_top)
      ((pullback.fst b (specMap A (LocalCompletion A))).appLE U.1 (pullback.fst b (specMap A (LocalCompletion A)) ⁻¹ᵁ U.1)
        le_rfl)
      ((pullback.snd b (specMap A (LocalCompletion A))).appLE ⊤ (pullback.fst b (specMap A (LocalCompletion A)) ⁻¹ᵁ U.1)
        le_top) :=
  (isIso_pushoutSection_iff (IsPullback.of_hasPullback b (specMap A (LocalCompletion A))) (by simp) (by simp)
    (by simp)).mp
    (isIso_pushoutSection_of_isAffineOpen _ _ _ _ (isAffineOpen_top _) (isAffineOpen_top _) U.2)

theorem appTop_eq_appLE {X Y : Scheme.{u}} (f : X ⟶ Y) : f.appTop = f.appLE ⊤ ⊤ le_top := by
  rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
  rfl

theorem exists_sub_mem_map_pow_sections_top (N : ℕ) (x : Γ(Spec (CommRingCat.of (LocalCompletion A)), ⊤)) :
    ∃ a : Γ(Spec (CommRingCat.of A), ⊤), x - (specMap A (LocalCompletion A)).appLE ⊤ ⊤ le_top a ∈
      (((maximalIdeal A).map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom) ^ N).map
        ((specMap A (LocalCompletion A)).appLE ⊤ ⊤ le_top).hom := by
  obtain ⟨a₀, ha₀⟩ := exists_sub_mem_map_maximalIdeal_pow N ((Scheme.ΓSpecIso (CommRingCat.of (LocalCompletion A))).hom x)
  refine ⟨(Scheme.ΓSpecIso (CommRingCat.of A)).inv a₀, ?_⟩
  have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap A (LocalCompletion A)))
  rw [appTop_eq_appLE] at hnat
  have h1 : (specMap A (LocalCompletion A)).appLE ⊤ ⊤ le_top ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a₀) =
      (Scheme.ΓSpecIso (CommRingCat.of (LocalCompletion A))).inv (algebraMap A (LocalCompletion A) a₀) := by
    rw [← CommRingCat.comp_apply, ← hnat]; rfl
  have h2 : x = (Scheme.ΓSpecIso (CommRingCat.of (LocalCompletion A))).inv
      ((Scheme.ΓSpecIso (CommRingCat.of (LocalCompletion A))).hom x) := by
    rw [← CommRingCat.comp_apply, Iso.hom_inv_id]; rfl
  rw [h1, h2, ← map_sub, ← Ideal.map_pow, Ideal.map_map, ← CommRingCat.hom_comp, hnat.symm,
    CommRingCat.hom_comp, ← Ideal.map_map]
  exact Ideal.mem_map_of_mem _ ha₀

theorem map_maximalIdeal_le_radical_ideal {S' : Scheme.{u}} (b : S' ⟶ Spec (CommRingCat.of A))
    (JX : (pullback b (specMap A (LocalCompletion A))).IdealSheafData)
    (hJX : (JX.support : Set ↑(pullback b (specMap A (LocalCompletion A)))) ⊆
        (pullback.snd b (specMap A (LocalCompletion A))).base ⁻¹' {closedPoint (LocalCompletion A)})
    (U : S'.affineOpens) :
    (((maximalIdeal A).map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom).map
        (b.appLE ⊤ U.1 le_top).hom).map ((pullback.fst b (specMap A (LocalCompletion A))).app U).hom ≤
      (JX.ideal ⟨pullback.fst b (specMap A (LocalCompletion A)) ⁻¹ᵁ U.1, U.2.preimage _⟩).radical := by
  set Kpt : (Spec (CommRingCat.of (LocalCompletion A))).IdealSheafData :=
    Scheme.IdealSheafData.ofIdealTop
      ((maximalIdeal (LocalCompletion A)).map (Scheme.ΓSpecIso (CommRingCat.of (LocalCompletion A))).inv.hom) with hKpt
  have hsupp : JX.support ≤ (Kpt.comap (pullback.snd b (specMap A (LocalCompletion A)))).support := by
    intro x hx
    have h1 : (pullback.snd b (specMap A (LocalCompletion A))).base x = closedPoint (LocalCompletion A) := hJX hx
    rw [Scheme.IdealSheafData.support_comap]
    show (pullback.snd b (specMap A (LocalCompletion A))).base x ∈ (Kpt.support : Set _)
    rw [hKpt, Scheme.IdealSheafData.coe_support_ofIdealTop, h1]
    have hz : closedPoint (LocalCompletion A) ∈ PrimeSpectrum.zeroLocus
        ((Scheme.ΓSpecIso (CommRingCat.of (LocalCompletion A))).inv.hom ⁻¹'
          ((maximalIdeal (LocalCompletion A)).map (Scheme.ΓSpecIso (CommRingCat.of (LocalCompletion A))).inv.hom :
            Set Γ(Spec (CommRingCat.of (LocalCompletion A)), ⊤))) := by
      rw [PrimeSpectrum.mem_zeroLocus]
      intro y hy
      have hb : Function.Bijective (Scheme.ΓSpecIso (CommRingCat.of (LocalCompletion A))).inv.hom :=
        ConcreteCategory.bijective_of_isIso _
      rw [Set.mem_preimage, SetLike.mem_coe, ← Ideal.mem_comap, Ideal.comap_map_of_bijective _ hb]
        at hy
      exact hy
    exact (Set.ext_iff.mp (Spec_zeroLocus (R := CommRingCat.of (LocalCompletion A)) _) _).mpr hz
  have hle := Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp hsupp
  rw [Scheme.IdealSheafData.vanishingIdeal_support] at hle
  have hV := hle ⟨pullback.fst b (specMap A (LocalCompletion A)) ⁻¹ᵁ U.1, U.2.preimage _⟩
  rw [Scheme.IdealSheafData.radical_ideal, Scheme.IdealSheafData.comap_ideal_eq_map_appLE Kpt _
    ⟨⊤, isAffineOpen_top _⟩ _ (by simp), hKpt, Scheme.IdealSheafData.ofIdealTop_ideal] at hV
  refine le_trans (le_of_eq ?_) hV
  rw [AdicCompletion.maximalIdeal_eq_map, Ideal.map_map, Ideal.map_map, Ideal.map_map, Ideal.map_map,
    Ideal.map_map]
  congr 1
  have hid : (Spec (CommRingCat.of (LocalCompletion A))).presheaf.map
      (homOfLE (le_top : (⊤ : (Spec (CommRingCat.of (LocalCompletion A))).Opens) ≤ ⊤)).op = 𝟙 _ := by
    rw [show homOfLE (le_top : (⊤ : (Spec (CommRingCat.of (LocalCompletion A))).Opens) ≤ ⊤) = 𝟙 _ from
      Subsingleton.elim _ _, op_id, CategoryTheory.Functor.map_id]
  have := congrArg CommRingCat.Hom.hom (ΓSpecIso_inv_comp_app_fst_eq_snd b U.1)
  simp only [CommRingCat.hom_comp] at this
  simp only [hid, CommRingCat.hom_id]
  exact this.trans (by rfl)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.LocalResolutionPropertyOfCompletion

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.LocalResolutionPropertyOfCompletion

theorem idealSheafDescendsAlongCompletion : IdealSheafDescendsAlongCompletion.{u} := by
  intro A _ _ _ S' b _ JX hJX
  refine ⟨JX.map (pullback.fst b (specMap A (LocalCompletion A))), comap_map_eq_of_isAffineHom _ JX ?_⟩
  intro U
  have hrad := map_maximalIdeal_le_radical_ideal b JX hJX U
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad
    ((((maximalIdeal A).fg_of_isNoetherianRing.map _).map _).map _)
  have hK : ((((maximalIdeal A).map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom) ^ N).map
      (b.appLE ⊤ U.1 le_top).hom).map ((pullback.fst b (specMap A (LocalCompletion A))).app U).hom ≤
        JX.ideal ⟨_, U.2.preimage _⟩ := by
    rw [Ideal.map_pow, Ideal.map_pow]; exact hN
  refine map_comap_eq_of_dense _ _ _ hK ?_
  intro t
  obtain ⟨r, hr⟩ := dense_of_isPushout (isPushout_sections_completion b U) _ (exists_sub_mem_map_pow_sections_top (A := A) N) t
  refine ⟨r, ?_⟩
  simpa only [Scheme.Hom.appLE_eq_app] using hr

theorem localResolutionPropertyOfCompletion_of_stalkMap (hCF : CompletionIsNoetherianComplete.{u}) (hF : StalkMapHasRegularLocalFibersOfPullback.{u}) : LocalResolutionPropertyOfCompletion.{u} :=
  localResolutionPropertyOfCompletion_of_idealSheafDescends hCF hF idealSheafDescendsAlongCompletion

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
