import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionByBlowup.IntegralOverIdeal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.Blowup

noncomputable section

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.BlowupCharts

def preimageToSpecIntegralClosure {S W : Scheme.{u}} (π : W ⟶ S) (U : S.affineOpens) :
    (π ⁻¹ᵁ (U : S.Opens)).toScheme ⟶
      Spec (CommRingCat.of (letI := (π.app U).hom.toAlgebra;
        integralClosure Γ(S, U) Γ(W, π ⁻¹ᵁ (U : S.Opens)))) :=
  (π ⁻¹ᵁ (U : S.Opens)).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (letI := (π.app U).hom.toAlgebra;
    (integralClosure Γ(S, U) Γ(W, π ⁻¹ᵁ (U : S.Opens))).val.toRingHom))

def normalizationChart {S W : Scheme.{u}} (π : W ⟶ S) [QuasiCompact π] [QuasiSeparated π] (U : S.affineOpens) :
    Spec (CommRingCat.of (letI := (π.app U).hom.toAlgebra;
        integralClosure Γ(S, U) Γ(W, π ⁻¹ᵁ (U : S.Opens)))) ⟶ π.normalization :=
  π.normalizationOpenCover.f U

instance instIsOpenImmersionNormChart {S W : Scheme.{u}} (π : W ⟶ S) [QuasiCompact π]
    [QuasiSeparated π] (U : S.affineOpens) :
    IsOpenImmersion (normalizationChart π U) := π.normalizationOpenCover.map_prop U

theorem preimageToSpecIntegralClosure_comp_normalizationChart {S W : Scheme.{u}} (π : W ⟶ S) [QuasiCompact π] [QuasiSeparated π]
    (U : S.affineOpens) :
    preimageToSpecIntegralClosure π U ≫ normalizationChart π U = (π ⁻¹ᵁ (U : S.Opens)).ι ≫ π.toNormalization := by
  rw [Scheme.Hom.ι_toNormalization]
  exact Category.assoc _ _ _

theorem range_normalizationChart {S W : Scheme.{u}} (π : W ⟶ S) [QuasiCompact π] [QuasiSeparated π]
    (U : S.affineOpens) :
    Set.range (normalizationChart π U).base = (π.fromNormalization ⁻¹ᵁ (U : S.Opens) : Set π.normalization) := by
  rw [Scheme.Hom.fromNormalization_preimage]
  rfl

theorem isBlowupAlongIdealSheaf_toNormalization_of_cover {S W : Scheme.{u}} (π : W ⟶ S) [QuasiCompact π] [QuasiSeparated π]
    (J : π.normalization.IdealSheafData) (𝒰 : Set S.affineOpens)
    (hcov : ∀ x : S, ∃ U ∈ 𝒰, x ∈ (U : S.Opens))
    (h : ∀ U ∈ 𝒰, Desingularization.Blowup.IsBlowupAlongIdealSheaf (preimageToSpecIntegralClosure π U) (J.comap (normalizationChart π U))) :
    Desingularization.Blowup.IsBlowupAlongIdealSheaf π.toNormalization J := by
  refine Desingularization.Blowup.IsBlowupAlongIdealSheaf.of_comap_of_isOpenImmersion_cover π.toNormalization J
    (fun U : 𝒰 => (π.fromNormalization ⁻¹ᵁ (U.1 : S.Opens)).toScheme)
    (fun U => (π.fromNormalization ⁻¹ᵁ (U.1 : S.Opens)).ι) (fun y => ?_) (fun U => ?_)
  · obtain ⟨U, hU, hy⟩ := hcov (π.fromNormalization.base y)
    refine ⟨⟨U, hU⟩, ?_⟩
    rw [Scheme.Opens.range_ι]
    exact hy
  · obtain ⟨U, hU𝒰⟩ := U
    set V := π.fromNormalization ⁻¹ᵁ (U : S.Opens) with hVdef
    have hrange : Set.range (normalizationChart π U).base = Set.range V.ι.base := by
      rw [Scheme.Opens.range_ι, hVdef, range_normalizationChart]
    let e := IsOpenImmersion.isoOfRangeEq (normalizationChart π U) V.ι hrange
    have he : e.hom ≫ V.ι = normalizationChart π U := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
    have h2 := (h U hU𝒰).comp_iso_hom e
    have hJ : (J.comap (normalizationChart π U)).comap e.inv = J.comap V.ι := by
      rw [← Scheme.IdealSheafData.comap_comp, ← he, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    rw [hJ] at h2
    have hO : π.toNormalization ⁻¹ᵁ V = π ⁻¹ᵁ (U : S.Opens) := by
      rw [hVdef, ← Scheme.Hom.comp_preimage, Scheme.Hom.toNormalization_fromNormalization]
    have hres : π.toNormalization ∣_ V = (W.isoOfEq hO).hom ≫ preimageToSpecIntegralClosure π U ≫ e.hom := by
      have e1 : (preimageToSpecIntegralClosure π U ≫ e.hom) ≫ V.ι = preimageToSpecIntegralClosure π U ≫ normalizationChart π U := by
        rw [Category.assoc, he]
      rw [← cancel_mono V.ι, morphismRestrict_ι, Category.assoc, e1, preimageToSpecIntegralClosure_comp_normalizationChart,
        ← Category.assoc, Scheme.isoOfEq_hom_ι]
    have h3 : Desingularization.Blowup.IsBlowupAlongIdealSheaf (π.toNormalization ∣_ V) (J.comap V.ι) := by
      rw [hres]
      exact h2.iso_hom_comp (W.isoOfEq hO)
    have h4 := h3.iso_hom_comp (pullbackRestrictIsoRestrict π.toNormalization V)
    rwa [pullbackRestrictIsoRestrict_hom_morphismRestrict] at h4

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.BlowupCharts
