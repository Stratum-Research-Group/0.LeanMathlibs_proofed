import Desingularization.FunctorialResolution.IntegralClosurePowers.IntegralOverIdeal
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.Blowup

noncomputable section

universe u

namespace Desingularization.FunctorialResolution.IntegralClosurePowers

def normalizationLocal {S W : Scheme.{u}} (π : W ⟶ S) (U : S.affineOpens) :
    (π ⁻¹ᵁ (U : S.Opens)).toScheme ⟶
      Spec (CommRingCat.of (letI := (π.app U).hom.toAlgebra;
        integralClosure Γ(S, U) Γ(W, π ⁻¹ᵁ (U : S.Opens)))) :=
  (π ⁻¹ᵁ (U : S.Opens)).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (letI := (π.app U).hom.toAlgebra;
    (integralClosure Γ(S, U) Γ(W, π ⁻¹ᵁ (U : S.Opens))).val.toRingHom))

def normalizationChart {S W : Scheme.{u}} (π : W ⟶ S) [QuasiCompact π] [QuasiSeparated π] (U : S.affineOpens) :
    Spec (CommRingCat.of (letI := (π.app U).hom.toAlgebra;
        integralClosure Γ(S, U) Γ(W, π ⁻¹ᵁ (U : S.Opens)))) ⟶ π.normalization :=
  π.normalizationOpenCover.f U

instance instIsOpenImmersionNormalizationChart {S W : Scheme.{u}} (π : W ⟶ S) [QuasiCompact π]
    [QuasiSeparated π] (U : S.affineOpens) :
    IsOpenImmersion (normalizationChart π U) := π.normalizationOpenCover.map_prop U

theorem normalizationLocal_comp {S W : Scheme.{u}} (π : W ⟶ S) [QuasiCompact π] [QuasiSeparated π]
    (U : S.affineOpens) :
    normalizationLocal π U ≫ normalizationChart π U = (π ⁻¹ᵁ (U : S.Opens)).ι ≫ π.toNormalization := by
  exact (Category.assoc _ _ _).trans (π.ι_toNormalization U).symm

theorem range_normalizationChart {S W : Scheme.{u}} (π : W ⟶ S) [QuasiCompact π] [QuasiSeparated π]
    (U : S.affineOpens) :
    Set.range (normalizationChart π U).base = (π.fromNormalization ⁻¹ᵁ (U : S.Opens) : Set π.normalization) := by
  rw [π.fromNormalization_preimage U]
  exact (Scheme.Hom.coe_opensRange _).symm

theorem isBlowup_definitions_agree {X X' : Scheme.{u}} (π : X' ⟶ X) (I : X.IdealSheafData) :
    Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π I ↔ Desingularization.Blowup.IsBlowupAlongIdealSheaf π I := by
  exact Iff.rfl

theorem isBlowup_toNormalization_of_local {S W : Scheme.{u}} (π : W ⟶ S) [QuasiCompact π] [QuasiSeparated π]
    (J : π.normalization.IdealSheafData) (𝒰 : Set S.affineOpens)
    (hcov : ∀ x : S, ∃ U ∈ 𝒰, x ∈ (U : S.Opens))
    (h : ∀ U ∈ 𝒰, Desingularization.Blowup.IsBlowupAlongIdealSheaf (normalizationLocal π U) (J.comap (normalizationChart π U))) :
    Desingularization.Blowup.IsBlowupAlongIdealSheaf π.toNormalization J := by
  have hcov' : ∀ x : π.normalization, ∃ i : 𝒰, x ∈ Set.range (normalizationChart π i.1).base := by
    intro x
    obtain ⟨U, hU, hx⟩ := hcov (π.fromNormalization.base x)
    refine ⟨⟨U, hU⟩, ?_⟩
    rw [range_normalizationChart]
    exact hx
  have key : ∀ U : 𝒰, Desingularization.Blowup.IsBlowupAlongIdealSheaf
      (pullback.snd π.toNormalization (normalizationChart π U.1)) (J.comap (normalizationChart π U.1)) := by
    intro U
    have hP : IsPullback (normalizationLocal π U.1) (π ⁻¹ᵁ (U.1 : S.Opens)).ι
        (normalizationChart π U.1) π.toNormalization := by
      refine IsOpenImmersion.isPullback _ _ _ _ (normalizationLocal_comp π U.1).symm ?_
      ext x
      change π.toNormalization.base x ∈ Set.range (normalizationChart π U.1).base ↔
        x ∈ Set.range (π ⁻¹ᵁ (U.1 : S.Opens)).ι.base
      rw [range_normalizationChart, Scheme.Opens.range_ι]
      change π.fromNormalization.base (π.toNormalization.base x) ∈ (U.1 : S.Opens) ↔ π.base x ∈ (U.1 : S.Opens)
      rw [← Scheme.Hom.comp_apply, Scheme.Hom.toNormalization_fromNormalization]
    have h' := (h U.1 U.2).iso_hom_comp hP.flip.isoPullback.symm
    simpa using h'
  exact Desingularization.Blowup.IsBlowupAlongIdealSheaf.of_comap_of_isOpenImmersion_cover
    π.toNormalization J (fun U : 𝒰 => _) (fun U => normalizationChart π U.1) hcov' key

end Desingularization.FunctorialResolution.IntegralClosurePowers
