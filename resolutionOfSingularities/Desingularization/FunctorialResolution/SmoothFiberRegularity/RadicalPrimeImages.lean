import Desingularization.FunctorialResolution.FlatRegularParameters.RegularSystems
import Desingularization.FunctorialResolution.Ingredients.FlatDescentAndRegularity
import Desingularization.FunctorialResolution.ReducednessUnderSmoothMaps.ReducednessOfSmoothAlgebras
import Desingularization.FunctorialResolution.RegularityAlongSmooth.BaseAndFiberCriterion
namespace Desingularization.FunctorialResolution.SmoothFiberRegularity.RadicalPrimeImages
open IsLocalRing
open scoped TensorProduct

universe u

section

theorem _root_.Desingularization.FunctorialResolution.SmoothFiberRegularity.isRadical_map_localization {S B : Type*} [CommRing S] [CommRing B] [Algebra S B] (M : Submonoid S)
    [IsLocalization M B] (J : Ideal S) (hJ : J.IsRadical) : (J.map (algebraMap S B)).IsRadical := by
  rintro x ⟨n, hn⟩
  obtain ⟨⟨s, t⟩, rfl⟩ := IsLocalization.mk'_surjective M x
  rw [← IsLocalization.mk'_pow, IsLocalization.mk'_mem_map_algebraMap_iff] at hn
  obtain ⟨v, hv, hvs⟩ := hn
  rw [IsLocalization.mk'_mem_map_algebraMap_iff]
  refine ⟨v, hv, hJ ⟨n + 1, ?_⟩⟩
  have : (v * s) ^ (n + 1) = v ^ n * s * (v * s ^ n) := by ring
  rw [this]
  exact J.mul_mem_left _ hvs

theorem _root_.Desingularization.FunctorialResolution.SmoothFiberRegularity.isRadical_map_of_smooth {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Algebra.Smooth R S]
    (p : Ideal R) [p.IsPrime] : (p.map (algebraMap R S)).IsRadical := by
  rw [Ideal.isRadical_iff_quotient_reduced]
  have : IsDomain (R ⧸ p) := Ideal.Quotient.isDomain p
  have : IsReduced ((R ⧸ p) ⊗[R] S) :=
    _root_.Desingularization.FunctorialResolution.ReducednessUnderSmoothMaps.isReduced_of_smooth (A := R ⧸ p) (B := (R ⧸ p) ⊗[R] S)
  let e1 := Algebra.TensorProduct.quotIdealMapEquivTensorQuot S p
  let e2 := Algebra.TensorProduct.comm R S (R ⧸ p)
  exact isReduced_of_injective (e1.toRingEquiv.trans e2.toRingEquiv).toRingHom
    (e1.toRingEquiv.trans e2.toRingEquiv).injective

section

variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [Algebra R S]
  [Algebra R A] [Algebra S B] (p : Ideal R) [p.IsPrime] (Q : Ideal S) [Q.IsPrime]
  [IsLocalization.AtPrime A p] [IsLocalization.AtPrime B Q] (φ : A →+* B)
  (hφ : φ.comp (algebraMap R A) = (algebraMap S B).comp (algebraMap R S))

include p Q hφ in
theorem _root_.Desingularization.FunctorialResolution.SmoothFiberRegularity.map_prime_isRadical [Algebra.Smooth R S] : ∀ P : Ideal A, P.IsPrime → (P.map φ).IsRadical := by
  intro P hP
  have hP0 : (P.comap (algebraMap R A)).IsPrime := Ideal.IsPrime.comap _
  have e : P = (P.comap (algebraMap R A)).map (algebraMap R A) :=
    (IsLocalization.map_under p.primeCompl A P).symm
  have : P.map φ = ((P.comap (algebraMap R A)).map (algebraMap R S)).map (algebraMap S B) := by
    conv_lhs => rw [e]
    rw [Ideal.map_map, hφ, ← Ideal.map_map]
  rw [this]
  exact _root_.Desingularization.FunctorialResolution.SmoothFiberRegularity.isRadical_map_localization Q.primeCompl _ (_root_.Desingularization.FunctorialResolution.SmoothFiberRegularity.isRadical_map_of_smooth _)

include hφ in
theorem _root_.Desingularization.FunctorialResolution.SmoothFiberRegularity.isRegularLocalRing_closed_fiber (hRF : _root_.Desingularization.FunctorialResolution.Ingredients.RegularIffOfFlatWithRegularClosedFiber.{u}) [Algebra.Smooth R S] [IsLocalRing A] (hQp : Q.comap (algebraMap R S) = p) :
    IsRegularLocalRing (B ⧸ (maximalIdeal A).map φ) := by
  have : Q.LiesOver p := ⟨hQp.symm⟩
  let _ := Localization.AtPrime.algebraOfLiesOver p Q
  obtain ⟨q, hq⟩ := _root_.Desingularization.FunctorialResolution.RegularityAlongSmooth.exists_fiber_prime p Q
  obtain ⟨ef⟩ := _root_.Desingularization.FunctorialResolution.RegularityAlongSmooth.fiber_localization_equiv p Q q.asIdeal hq
  have hreg := _root_.Desingularization.FunctorialResolution.RegularityAlongSmooth.regular_of_smooth_over_field hRF p.ResidueField (p.Fiber S) q.asIdeal
  have h1 := IsRegularLocalRing.of_ringEquiv ef
  let eB : B ≃ₐ[S] Localization.AtPrime Q := IsLocalization.algEquiv Q.primeCompl B (Localization.AtPrime Q)
  have hI : ((maximalIdeal A).map φ).map (eB.toRingEquiv : B →+* Localization.AtPrime Q) =
      (maximalIdeal (Localization.AtPrime p)).map
        (algebraMap (Localization.AtPrime p) (Localization.AtPrime Q)) := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p A, ← Localization.AtPrime.map_eq_maximalIdeal,
      Ideal.map_map, Ideal.map_map, Ideal.map_map]
    congr 1
    ext r
    have h := RingHom.congr_fun hφ r
    simp only [RingHom.comp_apply] at h ⊢
    rw [h, ← IsScalarTower.algebraMap_apply R (Localization.AtPrime p) (Localization.AtPrime Q),
      IsScalarTower.algebraMap_apply R S (Localization.AtPrime Q)]
    simp [eB]
  exact IsRegularLocalRing.of_ringEquiv (Ideal.quotientEquiv _ _ eB.toRingEquiv hI.symm).symm

end

end

end Desingularization.FunctorialResolution.SmoothFiberRegularity.RadicalPrimeImages
