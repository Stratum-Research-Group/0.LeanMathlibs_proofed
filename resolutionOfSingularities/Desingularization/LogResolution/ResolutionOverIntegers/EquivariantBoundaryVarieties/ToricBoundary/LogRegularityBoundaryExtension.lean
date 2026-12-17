import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.PolynomialEvaluationAdjoin
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.BoundaryExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {j : ℕ}
  [FaithfulSMul k K] [FaithfulSMul k K']

theorem isRegularLocalRing_of_isLocalOver (hB : ChartAxioms k) {φ : K →ₐ[k] K'} {θ : Fin j → K'} (hL : IsRationalFunctionExtension φ θ) {A R : Subalgebra k K}
    {R' : Subalgebra k K'} [IsRegularLocalRing R] (hAR : A ≤ R) (hR' : R' ∈ spec (laurentExtension φ θ A))
    (hlo : IsLocalOver φ R' R) : IsRegularLocalRing R' := by
  have hsp := hB.spec_iff.1 hR'
  have hθR : ∀ i, θ i ∈ R' ∧ (θ i)⁻¹ ∈ R' := fun i =>
    ⟨hsp.2.1 (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))),
     hsp.2.1 (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))⟩
  have hle : adjoinImage φ θ R ≤ R' := by
    apply Algebra.adjoin_le
    rintro _ (⟨a, ha, rfl⟩ | ⟨i, rfl⟩)
    · exact hlo.1 a ha
    · exact (hθR i).1
  have hd : (∏ i, θ i) ∈ adjoinImage φ θ R := prod_mem fun i _ => Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
  have hd0 : (∏ i, θ i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hL.1 i
  have hdU : IsUnitIn R' (∏ i, θ i) :=
    ⟨prod_mem fun i _ => (hθR i).1, hd0, by rw [← Finset.prod_inv_distrib]; exact prod_mem fun i _ => (hθR i).2⟩
  have hspec : R' ∈ spec (adjoinImage φ θ R) := by
    refine hB.spec_iff.2 ⟨hsp.1, hle, fun x hx => ?_⟩
    obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hsp.2.2 x hx
    obtain ⟨N₁, h1⟩ := exists_prod_pow_mul_mem_adjoinImage hAR hL.1 ha
    obtain ⟨N₂, h2⟩ := exists_prod_pow_mul_mem_adjoinImage hAR hL.1 hb
    refine ⟨(∏ i, θ i) ^ (N₁ + N₂) * a, ?_, (∏ i, θ i) ^ (N₁ + N₂) * b, ?_, isUnitIn_mul (isUnitIn_pow hdU _) hbU, ?_⟩
    · rw [pow_add, mul_comm ((∏ i, θ i) ^ N₁), mul_assoc]; exact mul_mem (pow_mem hd _) h1
    · rw [pow_add, mul_assoc]; exact mul_mem (pow_mem hd _) h2
    · rw [mul_div_mul_left _ _ (pow_ne_zero _ hd0)]
  obtain ⟨p, hp, hpU, -, hloc⟩ := hB.atPrime hle hspec
  let _ : Algebra (adjoinImage φ θ R) R' := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have : IsLocalization.AtPrime R' p := hloc
  let e := evalEquiv hL R
  let P : Ideal (MvPolynomial (Fin j) R) := p.comap e
  have hmax : P.comap (algebraMap R (MvPolynomial (Fin j) R)) = maximalIdeal R := by
    ext r
    show e (MvPolynomial.C r) ∈ p ↔ _
    rw [hpU, mem_maximalIdeal, mem_nonunits_iff, ← hB.isU_iff, evalEquiv_C, isUnitIn_map_iff hlo r.2]
  have hregm : IsRegularLocalRing (Localization.AtPrime (maximalIdeal R)) := by
    let e0 : R ≃ₐ[R] Localization.AtPrime (maximalIdeal R) :=
      IsLocalization.atUnits R (maximalIdeal R).primeCompl (fun x hx => by
        exact (by simpa [Ideal.primeCompl, mem_maximalIdeal, mem_nonunits_iff] using hx : IsUnit x))
    exact IsRegularLocalRing.of_ringEquiv e0.toRingEquiv
  have hreg := Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.isRegularLocalRing_localization_mvPolynomial_of_comap R (Fin j) P (Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.isRegularLocalRing_localization_of_eq hmax.symm hregm)
  have e1 := IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime P) (Localization.AtPrime p) e
    (e.map_primeCompl_comap_eq p)
  have e2 := (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) R').toRingEquiv
  exact IsRegularLocalRing.of_ringEquiv (e1.trans e2)

theorem isLogRegular_extendBoundary_of_one_mem (hB : ChartAxioms k) {φ : K →ₐ[k] K'} {θ : Fin j → K'} (hL : IsRationalFunctionExtension φ θ) {π : IdealSheaf k K}
    {A : Subalgebra k K} {S : Set K} (hA : IsNormalAffineChart A) (hGen : IsGeneratedOn A π S) {R : Subalgebra k K} (hR : R ∈ spec A)
    {R' : Subalgebra k K'} (hR' : R' ∈ spec (laurentExtension φ θ A)) (hlo : IsLocalOver φ R' R) (hG : IsLogRegular π R)
    (h1 : (1 : K) ∈ π R) : IsLogRegular (extendBoundary φ S) R' := by
  obtain ⟨hLoc, -, -, hNo, -⟩ := hB.pt ⟨A, hA, hR⟩
  have : IsLocalRing R := hB.loc_iff.1 hLoc
  have : IsNoetherianRing R := hNo
  have : IsRegularLocalRing R := ToricExtensionRegularity.isRegularLocalRing_of_logCoordinates hB hG.some h1
  have hAR : A ≤ R := (hB.spec_iff.1 hR).2.1
  have : IsRegularLocalRing R' := isRegularLocalRing_of_isLocalOver hB hL hAR hR' hlo
  refine ToricExtensionRegularity.nonempty_logCoordinates_of_isRegularLocalRing hB _ ?_
  have h := map_mem_spanIn_image hlo.1 (S := S) (x := 1) (by rw [← hGen.2 R hR]; exact h1)
  rwa [map_one] at h
end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.BoundaryExtension
