import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Blowup.BlowupProperties
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.BlowupUniqueness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.PullbackConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.IsNormalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.NormalSchemeSections
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupIsoOverDenseOpenSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.NormalizedBlowupUnique
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.isSchemeTheoreticallyDominant_toImage {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] :
    IsSchemeTheoreticallyDominant f.toImage := by
  refine ⟨?_⟩
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top (X := f.image)
    (fun U : Y.affineOpens => ⟨f.imageι ⁻¹ᵁ U.1, U.2.preimage f.imageι⟩) ?_ ?_
  · rw [eq_top_iff]
    rintro x -
    obtain ⟨V, hV, hxV, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens)
      (show f.imageι x ∈ (⊤ : Y.Opens) from trivial)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨V, hV⟩, hxV⟩
  · intro U
    rw [Scheme.Hom.ker_apply]
    exact (RingHom.injective_iff_ker_eq_bot _).mp (f.toImage_app_injective U)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.isReduced_image {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] [IsReduced X] : IsReduced f.image := by
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.isSchemeTheoreticallyDominant_toImage f
  exact IsSchemeTheoreticallyDominant.isReduced f.toImage

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.ker_support_eq_univ_of_dense {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] (hd : Dense (Set.range f)) :
    f.ker.support = ⊤ :=
  SetLike.coe_injective (by rw [f.support_ker, hd.closure_eq]; rfl)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.ker_le_nilradical_of_dense {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] (hd : Dense (Set.range f)) :
    f.ker ≤ Y.nilradical := by
  calc f.ker ≤ f.ker.radical := Scheme.IdealSheafData.le_radical _
    _ = Scheme.IdealSheafData.vanishingIdeal f.ker.support :=
        Scheme.IdealSheafData.vanishingIdeal_support.symm
    _ = Y.nilradical := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.ker_support_eq_univ_of_dense f hd, Scheme.IdealSheafData.vanishingIdeal_top]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.nilradical_le_ker_of_isReduced {X Y : Scheme.{u}} (g : X ⟶ Y) [QuasiCompact g] [IsReduced X] :
    Y.nilradical ≤ g.ker := by
  intro U x hx
  rw [Scheme.Hom.ker_apply, RingHom.mem_ker]
  obtain ⟨n, hn⟩ := hx
  have h0 : x ^ n = 0 := (Submodule.mem_bot _).mp hn
  exact IsNilpotent.eq_zero ⟨n, by rw [← map_pow, h0, map_zero]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.isIso_of_isIso_comp_mono {P Q R : Scheme.{u}} (a : P ⟶ Q) (m : Q ⟶ R) [Mono m] (h : IsIso (a ≫ m)) : IsIso a := by
  haveI : IsSplitEpi m := ⟨⟨inv (a ≫ m) ≫ a, by simp⟩⟩
  haveI : IsIso m := isIso_of_mono_of_isSplitEpi _
  exact IsIso.of_isIso_comp_right a m

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.isNormalization_of_closedImmersion_lift {B W B₀ : Scheme.{u}} (ν : W ⟶ B) (i : B₀ ⟶ B) [IsClosedImmersion i] (ν₀ : W ⟶ B₀)
    (hν₀ : ν₀ ≫ i = ν) (hi : Function.Surjective i) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.IsNormalization ν) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.IsNormalization ν₀ := by
  subst hν₀
  obtain ⟨hf, hn, U, hU, hiso, hp⟩ := h
  haveI : IsFinite ν₀ := IsFinite.of_comp ν₀ i
  refine ⟨inferInstance, hn, i ⁻¹ᵁ U, ?_, ?_, ?_⟩
  · rw [dense_iff_inter_open]
    rintro P hP ⟨p, hp⟩
    obtain ⟨O, hO, rfl⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.mp hP
    obtain ⟨b, hbO, hbU⟩ := hU.inter_open_nonempty O hO ⟨i p, hp⟩
    obtain ⟨x, rfl⟩ := hi b
    exact ⟨x, hbO, hbU⟩
  · rw [morphismRestrict_comp] at hiso
    haveI := hiso
    haveI : IsClosedImmersion (i ∣_ U) := IsZariskiLocalAtTarget.restrict (P := @IsClosedImmersion) inferInstance U
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.isIso_of_isIso_comp_mono _ _ hiso
  · exact hp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.normalized_blowup_unique : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.NormalizedBlowupUnique.{u} := by
  intro S W W' _ π π' I h h'
  obtain ⟨B, b, ν, hb, rfl, hf, hn, U, hU, hi, hp⟩ := h
  obtain ⟨B', b', ν', hb', rfl, hf', hn', U', hU', hi', hp'⟩ := h'
  obtain ⟨eB, heB⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.blowup_unique_up_to_iso hb hb'
  haveI : LocallyOfFiniteType b := _root_.Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf hb
  haveI : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian b
  have hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.IsNormalization ν := ⟨hf, hn, U, hU, hi, hp⟩
  have hN' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.IsNormalization (ν' ≫ eB.hom) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.isNormalization_comp_iso ⟨hf', hn', U', hU', hi', hp'⟩ eB
  haveI : IsReduced W := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.isReduced_of_isNormalScheme hn
  haveI : IsReduced W' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.isReduced_of_isNormalScheme hn'
  haveI := hi
  have hd : Dense (Set.range ν) := hU.mono (fun y hy => by
    obtain ⟨x, -, hx⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.exists_mem_preimage_eq_of_isIso_restrict ν U hy
    exact ⟨x, hx⟩)
  have hker : ν.imageι.ker ≤ (ν' ≫ eB.hom).ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.ker_le_nilradical_of_dense ν hd).trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.nilradical_le_ker_of_isReduced _)
  have hsurj : Function.Surjective ν.imageι := by
    intro y
    have hy : y ∈ (ν.ker.support : Set B) := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.ker_support_eq_univ_of_dense ν hd]; trivial
    rw [← Scheme.IdealSheafData.range_subschemeι] at hy
    exact hy
  haveI : IsReduced ν.image := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.isReduced_image ν
  haveI : IsLocallyNoetherian ν.image := LocallyOfFiniteType.isLocallyNoetherian ν.imageι
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.isNormalization_of_closedImmersion_lift ν ν.imageι ν.toImage ν.toImage_imageι hsurj hN
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.isNormalization_of_closedImmersion_lift _ ν.imageι (IsClosedImmersion.lift ν.imageι (ν' ≫ eB.hom) hker)
    (IsClosedImmersion.lift_fac _ _ hker) hsurj hN'
  obtain ⟨e, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.normalization_unique _ _ _ _ _ h2 h1
  refine ⟨e, ?_⟩
  calc e.hom ≫ ν ≫ b = (e.hom ≫ ν.toImage) ≫ ν.imageι ≫ b := by
        rw [Category.assoc, reassoc_of% ν.toImage_imageι]
    _ = ν' ≫ eB.hom ≫ b := by
        rw [he, ← Category.assoc, IsClosedImmersion.lift_fac, Category.assoc]
    _ = ν' ≫ b' := by rw [heB]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.NormalizedBlowupUnique
