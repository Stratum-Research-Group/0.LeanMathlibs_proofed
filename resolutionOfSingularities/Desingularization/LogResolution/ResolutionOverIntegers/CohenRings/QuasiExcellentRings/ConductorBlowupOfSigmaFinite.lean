import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompleteLocalResolutionReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.GermNonZeroOfDense
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.ConductorBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.SigmaEffectiveCartier
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.NormalizationIsoNearRegularPoint
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

open Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IdealSectionsFromBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ConductorBlowupOfNormalization

theorem normalizationStalkSurjectiveAtNormal_of_sigmaDescIsFinite (hF : SigmaDescIsFinite.{u}) : NormalizationStalkSurjectiveAtNormal.{u} := by
  intro Y _ hred ι _ X ν hfin hnorm U y hy hdom hic b
  have : IsReduced Y := hred
  have : IsFinite (Sigma.desc ν) := hF ι Y X ν hfin
  have : ∀ i, IsIntegral (X i) := fun i => (hnorm.1 i).1
  obtain ⟨V, hVd, hVpd, hVi⟩ := hnorm.2
  obtain ⟨s, hs⟩ := exists_pow_forall_idealSectionsComeFromBase (Sigma.desc ν)
  have hccV : ∀ z ∈ V, z ∉ ((nonIsoLocusIdeal (Sigma.desc ν)) ^ s).support := by
    intro z hz hzc
    have h1 : z ∈ ((nonIsoLocusIdeal (Sigma.desc ν)).support : Set Y) :=
      Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.support_pow_le _ s hzc
    rw [coe_support_nonIsoLocusIdeal] at h1
    exact h1 ⟨V, hz, hVi⟩
  obtain ⟨t₀, ht₀cc, ht₀⟩ := exists_mem_ideal_germ_ne_zero_of_dense _ V hVd hccV U y hy
  have hinj := app_injective_of_isReduced (Sigma.desc ν) V hVd hVi U.1
  let φ := ((Sigma.desc ν).app U.1).hom
  have hgood : ∀ b' : Γ(∐ X, Sigma.desc ν ⁻¹ᵁ U.1), ∃ a, φ a = φ t₀ * b' := by
    intro b'
    have hG : IdealSectionsComeFromBase (Sigma.desc ν) (((nonIsoLocusIdeal (Sigma.desc ν)) ^ s).comap (Sigma.desc ν)) U := by
      rw [Scheme.IdealSheafData.comap_pow]
      exact hs U
    apply hG
    rw [ideal_comap_preimage_eq_map]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ht₀cc)
  obtain ⟨a, ha⟩ := hgood b
  let _ := TopCat.Presheaf.algebra_section_stalk Y.presheaf (⟨y, hy⟩ : U.1)
  have hlocY := U.2.isLocalization_stalk ⟨y, hy⟩
  let τ := algebraMap Γ(Y, U.1) (Y.presheaf.stalk y)
  let K := FractionRing (Y.presheaf.stalk y)
  have hτt₀ : τ t₀ ≠ 0 := ht₀
  obtain ⟨P, hPm, hPb⟩ := ((Sigma.desc ν).finite_app U.1 U.2).to_isIntegral b
  have hQ : Polynomial.eval a (P.scaleRoots t₀) = 0 := by
    apply hinj
    rw [map_zero, ← Polynomial.eval₂_at_apply, ha, Polynomial.scaleRoots_eval₂_mul, hPb, mul_zero]
  let ψ : Γ(Y, U.1) →+* K := (algebraMap (Y.presheaf.stalk y) K).comp τ
  have hψt : ψ t₀ ≠ 0 := by
    intro h
    apply hτt₀
    exact IsFractionRing.injective (Y.presheaf.stalk y) K (h.trans (map_zero _).symm)
  let x : K := ψ a / ψ t₀
  have hx : ψ t₀ * x = ψ a := mul_div_cancel₀ _ hψt
  have hev : Polynomial.eval₂ ψ x P = 0 := by
    have e1 := Polynomial.scaleRoots_eval₂_mul (p := P) ψ x t₀
    rw [hx, Polynomial.eval₂_at_apply, hQ, map_zero] at e1
    exact (mul_eq_zero.1 e1.symm).resolve_left (pow_ne_zero _ hψt)
  have hxint : IsIntegral (Y.presheaf.stalk y) x :=
    ⟨P.map τ, hPm.map τ, by rw [Polynomial.eval₂_map]; exact hev⟩
  obtain ⟨e', he'⟩ := IsIntegrallyClosed.isIntegral_iff.1 hxint
  have hae : τ a = τ t₀ * e' := by
    apply IsFractionRing.injective (Y.presheaf.stalk y) K
    rw [map_mul, he']
    exact hx.symm
  obtain ⟨⟨e, ⟨s₁, hs₁⟩⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (U.2.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl e'
  dsimp only at hae
  have hae2 : τ (a * s₁) = τ (t₀ * e) := by
    rw [map_mul, hae, map_mul, mul_assoc, IsLocalization.mk'_spec]
  obtain ⟨⟨s₂, hs₂⟩, hs₂e⟩ := (IsLocalization.eq_iff_exists
    (U.2.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl (Y.presheaf.stalk y)).1 hae2
  let c := φ (s₂ * s₁) * b - φ (s₂ * e)
  have hc0 : φ t₀ * c = 0 := by
    have h1 : φ t₀ * c = φ (s₂ * (a * s₁)) - φ (s₂ * (t₀ * e)) := by
      simp only [c, map_mul]
      rw [ha]
      ring
    rw [h1, hs₂e, sub_self]
  have hgerm : ∀ (x : ↑(∐ X : Scheme.{u})) (hx : x ∈ Sigma.desc ν ⁻¹ᵁ U.1),
      (Sigma.desc ν).base x = y → (∐ X).presheaf.germ _ x hx c = 0 := by
    intro x hx hxy
    have hd : ∀ z, z = y → IsDomain (Y.presheaf.stalk z) := by rintro z rfl; exact hdom
    have := hd _ hxy
    have hnz : ∀ z (hz : z ∈ U.1), z = y → Y.presheaf.germ U.1 z hz t₀ ≠ 0 := by
      rintro z hz rfl; exact ht₀
    exact germ_eq_zero_of_mul_eq_zero ν V hVpd hVi U x hx t₀ (hnz _ hx hxy) c hc0
  obtain ⟨v, hv, hvc⟩ := exists_not_mem_primeIdealOf_mul_eq_zero (Sigma.desc ν) U y hy c hgerm
  refine ⟨v * (s₂ * s₁), ?_, v * (s₂ * e), ?_⟩
  · exact (U.2.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl.mul_mem hv
      ((U.2.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl.mul_mem hs₂ hs₁)
  · show φ (v * (s₂ * s₁)) * b = φ (v * (s₂ * e))
    have h1 : φ (s₂ * s₁) * b = c + φ (s₂ * e) := by simp only [c]; ring
    rw [map_mul, mul_assoc, h1, mul_add, hvc, zero_add, ← map_mul]

theorem normalizationIsoNearRegularPoint_of_sigmaDescIsFinite (hF : SigmaDescIsFinite.{u}) : NormalizationIsoNearRegularPoint.{u} :=
  normalizationIsoNearRegularPoint_of_stalkSurjective hF (normalizationStalkSurjectiveAtNormal_of_sigmaDescIsFinite hF)

theorem isRegularNormalizationStalkOfRegular_of_sigmaDescIsFinite (hF : SigmaDescIsFinite.{u}) : IsRegularNormalizationStalkOfRegular.{u} :=
  isRegularNormalizationStalkOfRegular_of_isoNearRegular (normalizationIsoNearRegularPoint_of_sigmaDescIsFinite hF)

theorem conductorBlowupOfNormalization_of_sigmaDescIsFinite (hF : SigmaDescIsFinite.{u}) (hB : SigmaBlowupIsBlowup.{u}) : ConductorBlowupOfNormalization.{u} :=
  conductorBlowupOfNormalization_of_sigmaDesc (normalizationIsoNearRegularPoint_of_sigmaDescIsFinite hF) hF hB sigmaIsEffectiveCartierOfComap

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
