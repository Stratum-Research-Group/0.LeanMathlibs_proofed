import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.JacobianCriterion.IntermediateLocalizationAway
universe u
namespace Desingularization.LogResolution.JacobianResolution.IntermediateLocalization

theorem IsIntermediateLocalizationAway.exists_comp_localizationAway {B B₁ : Type u} [CommRing B] [CommRing B₁] {β : B →+* B₁} {g : B} (h : IsIntermediateLocalizationAway β g) (a : B₁) :
    ∃ (n : ℕ) (a' : B), β g ^ n * a = β a' ∧ IsIntermediateLocalizationAway ((algebraMap B₁ (Localization.Away a)).comp β) (g * a') := by
  obtain ⟨n, a', ha'⟩ := h.den a
  have hu : IsUnit (algebraMap B₁ (Localization.Away a) a) := IsLocalization.Away.algebraMap_isUnit a
  refine ⟨n, a', ha', fun b hb => ?_, fun z => ?_, ?_, ?_⟩
  · obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers a) (Localization.Away a) (β b)).1 hb
    obtain ⟨j, hj⟩ := h.ker (a' ^ k * b) (by
      rw [map_mul, map_pow, ← ha', mul_pow, mul_assoc]; simp only at hk; rw [hk, mul_zero])
    exact ⟨j + k, by
      have : (g * a') ^ (j + k) * b = g ^ k * a' ^ j * (g ^ j * (a' ^ k * b)) := by ring
      rw [this, hj, mul_zero]⟩
  · obtain ⟨⟨w, _, k, rfl⟩, hw⟩ := IsLocalization.surj (Submonoid.powers a) z
    obtain ⟨j, r, hr⟩ := h.den w
    refine ⟨j + k, g ^ k * a' ^ j * g ^ (n * k) * r, ?_⟩
    simp only [RingHom.comp_apply, map_mul, map_pow, ← hr] at hw ⊢
    rw [← hw, ← ha']
    simp only [map_mul, map_pow]
    ring
  · have hg : algebraMap B₁ (Localization.Away a) (β g) ∈ nonZeroDivisors (Localization.Away a) :=
      IsLocalization.map_nonZeroDivisors_le (Submonoid.powers a) _ ⟨_, h.nzd, rfl⟩
    rw [RingHom.comp_apply, map_mul, ← ha', map_mul, map_mul, map_pow]
    exact mul_mem hg (mul_mem (pow_mem hg n) hu.mem_nonZeroDivisors)
  · exact RingHom.FiniteType.comp (RingHom.finiteType_algebraMap.2 inferInstance) h.ft

open Desingularization.LogResolution.CharZeroEmbeddedResolution Desingularization.Blowup HomogeneousLocalization in
theorem isIntermediateLocalizationAway_chartRingHom {B : Type u} [CommRing B] [IsNoetherianRing B] (I : Ideal B) (g : I) :
    IsIntermediateLocalizationAway (Desingularization.Blowup.chartRingHom I g) (g : B) := by
  have hv : ∀ r, HomogeneousLocalization.val (Desingularization.Blowup.chartRingHom I g r) =
      Localization.mk ((Desingularization.Blowup.reesDegreeZeroEquiv I r : reesAlgebra I)) (1 : Submonoid.powers (Desingularization.Blowup.reesGenerator I g)) := fun _ => rfl
  refine ⟨fun b hb => ?_, fun z => ?_, Desingularization.Blowup.chartRingHom_mem_nonZeroDivisors I g, ?_⟩
  · have h1 := congrArg HomogeneousLocalization.val hb
    rw [hv, val_zero, Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff] at h1
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := h1
    have h2 := congrArg (fun q : reesAlgebra I => Polynomial.coeff (q : Polynomial B) n) hn
    refine ⟨n, ?_⟩
    simpa [Desingularization.Blowup.reesDegreeZeroEquiv_coe_coe, Polynomial.monomial_pow] using h2
  · obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (Desingularization.Blowup.reesGrading I) (Desingularization.Blowup.reesGenerator_mem_reesGrading I g) z
    obtain ⟨r, hr⟩ := (Desingularization.Blowup.mem_reesGrading_iff_monomial I _ a).1 ha
    refine ⟨n, r, ?_⟩
    rw [← map_pow, ext_iff_val, val_mul, hv, hv, Away.val_mk, Localization.mk_mul, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    apply Subtype.ext
    have h2 := hr.2
    rw [smul_eq_mul, mul_one] at h2
    have h3 : (a : Polynomial B) * Polynomial.C (g : B) ^ n = Polynomial.monomial n (r * (g : B) ^ n) := by
      rw [h2, ← Polynomial.C_pow, Polynomial.monomial_mul_C]
    simpa [Polynomial.monomial_pow, Polynomial.C_mul_monomial, mul_comm] using h3
  · have : Algebra.FiniteType (Desingularization.Blowup.reesGrading I 0) (Away (Desingularization.Blowup.reesGrading I) (Desingularization.Blowup.reesGenerator I g)) :=
      Away.finiteType _ 1 (Desingularization.Blowup.reesGenerator_mem_reesGrading I g)
    exact RingHom.FiniteType.comp (RingHom.finiteType_algebraMap.2 this)
      (RingHom.FiniteType.of_surjective _ (Desingularization.Blowup.reesDegreeZeroEquiv I).surjective)

end Desingularization.LogResolution.JacobianResolution.IntermediateLocalization
