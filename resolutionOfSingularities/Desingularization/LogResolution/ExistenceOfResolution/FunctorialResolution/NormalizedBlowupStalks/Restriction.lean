import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.DenseRestrictions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.NormalityFromStalks
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.ChartModel
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.ColoredRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupIsoOverDenseOpen
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalNonZeroDivisor
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalNonZeroDivisorSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.EtaleCoordinates.IdealSheafOpenRestrictionSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.Restriction
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.isNormalizedBlowup_restrict {S W : Scheme.{u}} {π : W ⟶ S} {I : S.IdealSheafData} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π I) (U : S.Opens) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup (π ∣_ U) (I.comap U.ι) := by
  obtain ⟨B, b, ν, hb, rfl, hfin, hN, UB, hUd, hUi, hUd'⟩ := h
  have hb' : _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf b I := hb
  have key : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup (ν ∣_ (b ⁻¹ᵁ U) ≫ b ∣_ U) (I.comap U.ι) := by
    refine ⟨b ⁻¹ᵁ U, b ∣_ U, ν ∣_ (b ⁻¹ᵁ U), _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.isBlowupAlongIdealSheaf_morphismRestrict_restrictIdeal hb' U,
      rfl, inferInstance, ?_, (b ⁻¹ᵁ U).ι ⁻¹ᵁ UB,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.dense_restrict_preimage _ _ hUd, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.isIso_restrict_restrict ν _ UB hUi, ?_⟩
    · intro y
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.normal_stalk_source_of_isIso_stalkMap (ν ⁻¹ᵁ (b ⁻¹ᵁ U)).ι y (hN _)
    · have hd := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.dense_restrict_preimage (ν ⁻¹ᵁ (b ⁻¹ᵁ U)) (ν ⁻¹ᵁ UB) hUd'
      refine Dense.mono ?_ hd
      intro y hy
      show ((ν ∣_ (b ⁻¹ᵁ U)).base y).1 ∈ UB
      rw [morphismRestrict_base_coe]
      exact hy
  rw [morphismRestrict_comp]
  exact key

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.ideal_ne_bot_of_isNormalizedBlowup {S W : Scheme.{u}} {π : W ⟶ S} {I : S.IdealSheafData} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π I) (V : S.affineOpens)
    (x : W) (hx : x ∈ π ⁻¹ᵁ V.1) : I.ideal V ≠ ⊥ := by
  intro hV
  obtain ⟨U', f, hxU', hf, hgen⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isLocallyPrincipalNonZeroDivisor_comap_of_isNormalizedBlowup h x
  obtain ⟨_, ⟨U'', hU'', rfl⟩, hxU'', hle⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ (U'.1 ⊓ π ⁻¹ᵁ V.1 : W.Opens) from ⟨hxU', hx⟩) (U'.1 ⊓ π ⁻¹ᵁ V.1).isOpen
  let U2 : W.affineOpens := ⟨U'', hU''⟩
  have h1 : U2 ≤ U' := fun y hy => (hle hy).1
  have h2 : (U2 : W.Opens) ≤ π ⁻¹ᵁ V.1 := fun y hy => (hle hy).2
  have key := _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE I π V U2 h2
  rw [hV, Ideal.map_bot] at key
  have hf0 : (W.presheaf.map (homOfLE h1).op).hom f = 0 := by
    have hmem : f ∈ (I.comap π).ideal U' := by rw [hgen]; exact Ideal.subset_span rfl
    have hc := (I.comap π).ideal_le_comap_ideal h1 hmem
    rw [Ideal.mem_comap, key] at hc
    exact hc
  have hg : (W.presheaf.germ U'.1 x hxU').hom f = 0 := by
    rw [← TopCat.Presheaf.germ_res_apply W.presheaf (homOfLE h1) x hxU'']
    erw [hf0]
    exact map_zero _
  let _ : Algebra Γ(W, U'.1) (W.presheaf.stalk x) := (W.presheaf.germ U'.1 x hxU').hom.toAlgebra
  have := U'.2.isLocalization_stalk ⟨x, hxU'⟩
  obtain ⟨⟨s, hs⟩, hsf⟩ := (IsLocalization.map_eq_zero_iff (U'.2.primeIdealOf ⟨x, hxU'⟩).asIdeal.primeCompl
    (W.presheaf.stalk x) f).1 hg
  have hs0 : s = 0 := by
    have hsf' : s * f = 0 := hsf
    exact (mem_nonZeroDivisors_iff.1 hf).2 s hsf'
  exact hs (hs0 ▸ Ideal.zero_mem _)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.Restriction
