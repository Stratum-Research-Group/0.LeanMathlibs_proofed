import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IntegralOverIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizationAffineCover
namespace Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizationAffineCoverSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.toSpecIntegralClosure {S W : Scheme.{u}} (π : W ⟶ S) (U : S.affineOpens) :
    (π ⁻¹ᵁ (U : S.Opens)).toScheme ⟶
      Spec (CommRingCat.of (letI := (π.app U).hom.toAlgebra;
        integralClosure Γ(S, U) Γ(W, π ⁻¹ᵁ (U : S.Opens)))) :=
  (π ⁻¹ᵁ (U : S.Opens)).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (letI := (π.app U).hom.toAlgebra;
    (integralClosure Γ(S, U) Γ(W, π ⁻¹ᵁ (U : S.Opens))).val.toRingHom))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.toSpecIntegralClosure_comp_normalizationChart {S W : Scheme.{u}} (π : W ⟶ S) [QuasiCompact π] [QuasiSeparated π]
    (U : S.affineOpens) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.toSpecIntegralClosure π U ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.normalizationChart π U = (π ⁻¹ᵁ (U : S.Opens)).ι ≫ π.toNormalization := by
  rw [Scheme.Hom.ι_toNormalization]
  exact Category.assoc _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.range_normalizationChart {S W : Scheme.{u}} (π : W ⟶ S) [QuasiCompact π] [QuasiSeparated π]
    (U : S.affineOpens) :
    Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.normalizationChart π U).base = (π.fromNormalization ⁻¹ᵁ (U : S.Opens) : Set π.normalization) := by
  rw [Scheme.Hom.fromNormalization_preimage]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.isBlowupAlongIdealSheaf_toNormalization_of_affine_cover {S W : Scheme.{u}} (π : W ⟶ S) [QuasiCompact π] [QuasiSeparated π]
    (J : π.normalization.IdealSheafData) (𝒰 : Set S.affineOpens)
    (hcov : ∀ x : S, ∃ U ∈ 𝒰, x ∈ (U : S.Opens))
    (h : ∀ U ∈ 𝒰, _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.toSpecIntegralClosure π U) (J.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.normalizationChart π U))) :
    _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf π.toNormalization J := by
  refine _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf.of_comap_of_isOpenImmersion_cover π.toNormalization J
    (fun U : 𝒰 => (π.fromNormalization ⁻¹ᵁ (U.1 : S.Opens)).toScheme)
    (fun U => (π.fromNormalization ⁻¹ᵁ (U.1 : S.Opens)).ι) (fun y => ?_) (fun U => ?_)
  · obtain ⟨U, hU, hy⟩ := hcov (π.fromNormalization.base y)
    refine ⟨⟨U, hU⟩, ?_⟩
    rw [Scheme.Opens.range_ι]
    exact hy
  · obtain ⟨U, hU𝒰⟩ := U
    set V := π.fromNormalization ⁻¹ᵁ (U : S.Opens) with hVdef
    have hrange : Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.normalizationChart π U).base = Set.range V.ι.base := by
      rw [Scheme.Opens.range_ι, hVdef, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.range_normalizationChart]
    let e := IsOpenImmersion.isoOfRangeEq (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.normalizationChart π U) V.ι hrange
    have he : e.hom ≫ V.ι = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.normalizationChart π U := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
    have h2 := (h U hU𝒰).comp_iso_hom e
    have hJ : (J.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.normalizationChart π U)).comap e.inv = J.comap V.ι := by
      rw [← Scheme.IdealSheafData.comap_comp, ← he, ← Category.assoc, Iso.inv_hom_id,
        Category.id_comp]
    rw [hJ] at h2
    have hO : π.toNormalization ⁻¹ᵁ V = π ⁻¹ᵁ (U : S.Opens) := by
      rw [hVdef, ← Scheme.Hom.comp_preimage, Scheme.Hom.toNormalization_fromNormalization]
    have hres : π.toNormalization ∣_ V = (W.isoOfEq hO).hom ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.toSpecIntegralClosure π U ≫ e.hom := by
      have e1 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.toSpecIntegralClosure π U ≫ e.hom) ≫ V.ι = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.toSpecIntegralClosure π U ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.normalizationChart π U := by
        rw [Category.assoc, he]
      rw [← cancel_mono V.ι, morphismRestrict_ι, Category.assoc, e1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.toSpecIntegralClosure_comp_normalizationChart,
        ← Category.assoc, Scheme.isoOfEq_hom_ι]
    have h3 : _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf (π.toNormalization ∣_ V) (J.comap V.ι) := by
      rw [hres]
      exact h2.iso_hom_comp (W.isoOfEq hO)
    have h4 := h3.iso_hom_comp (pullbackRestrictIsoRestrict π.toNormalization V)
    rwa [pullbackRestrictIsoRestrict_hom_morphismRestrict] at h4

end

end
end Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizationAffineCoverSupplement
