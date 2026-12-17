import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.ExtendBoundarySnc
import Desingularization.LogResolution.ResolutionOverIntegers.RegularQuotients.RegularSystemOfParametersPolynomial
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.PrincipalSncRegularMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.PrincipalSncOfRegularMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.RegularParametersCotangent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLocus
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.BoundaryExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc IsLocalRing
universe u

variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {j : ℕ}
  [FaithfulSMul k K] [FaithfulSMul k K']

theorem isPartOfRegularSystemOfParameters_map_of_isLocalOver (hB : ChartAxioms k) {φ : K →ₐ[k] K'} {θ : Fin j → K'} (hL : IsRationalFunctionExtension φ θ) {A R : Subalgebra k K}
    {R' : Subalgebra k K'} [IsRegularLocalRing R] [IsLocalRing R'] (hAR : A ≤ R) (hR' : R' ∈ spec (laurentExtension φ θ A))
    (hlo : IsLocalOver φ R' R) {s : ℕ} {x : Fin s → R} (hx : IsPartOfRegularSystemOfParameters x) :
    IsPartOfRegularSystemOfParameters (fun l => (⟨φ (x l), hlo.1 _ (x l).2⟩ : R')) := by
  have hsp := hB.spec_iff.1 hR'
  have hθR : ∀ i, θ i ∈ R' ∧ (θ i)⁻¹ ∈ R' := fun i =>
    ⟨hsp.2.1 (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))),
     hsp.2.1 (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))⟩
  have hle : adjoinImage φ θ R ≤ R' := by
    apply Algebra.adjoin_le
    rintro _ (⟨a, ha, rfl⟩ | ⟨i, rfl⟩)
    · exact hlo.1 a ha
    · exact (hθR i).1
  have hd : (∏ i, θ i) ∈ adjoinImage φ θ R :=
    prod_mem fun i _ => Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
  have hd0 : (∏ i, θ i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hL.1 i
  have hdU : IsUnitIn R' (∏ i, θ i) :=
    ⟨prod_mem fun i _ => (hθR i).1, hd0, by
      rw [← Finset.prod_inv_distrib]; exact prod_mem fun i _ => (hθR i).2⟩
  have hspec : R' ∈ spec (adjoinImage φ θ R) := by
    refine hB.spec_iff.2 ⟨hsp.1, hle, fun x hx => ?_⟩
    obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hsp.2.2 x hx
    obtain ⟨N₁, h1⟩ := exists_prod_pow_mul_mem_adjoinImage hAR hL.1 ha
    obtain ⟨N₂, h2⟩ := exists_prod_pow_mul_mem_adjoinImage hAR hL.1 hb
    refine ⟨(∏ i, θ i) ^ (N₁ + N₂) * a, ?_, (∏ i, θ i) ^ (N₁ + N₂) * b, ?_,
      isUnitIn_mul (isUnitIn_pow hdU _) hbU, ?_⟩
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
  let e0 : R ≃ₐ[R] Localization.AtPrime (maximalIdeal R) :=
    IsLocalization.atUnits R (maximalIdeal R).primeCompl (fun x hx => by
      exact (by simpa [Ideal.primeCompl, mem_maximalIdeal, mem_nonunits_iff] using hx : IsUnit x))
  have h0 : IsPartOfRegularSystemOfParameters (fun l => algebraMap R (Localization.AtPrime (maximalIdeal R)) (x l)) := by
    have := GradedChartRing.isPartOfRegularSystemOfParameters_map_ringEquiv e0.toRingEquiv hx
    exact (funext fun l => e0.commutes (x l) : (fun l => e0.toRingEquiv (x l)) = _) ▸ this
  have h1 := (RegularQuotientsAndSymmetricAlgebras.RegularParametersOfPolynomialRing.isRegularLocalRing_mvPolynomial_and_parameters j R (maximalIdeal R) P s x hmax
    (IsRegularLocalRing.of_ringEquiv e0.toRingEquiv) h0).2
  let e1 := IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime P) (Localization.AtPrime p) e
    (e.map_primeCompl_comap_eq p)
  let e2 := (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) R').toRingEquiv
  have h2 := GradedChartRing.isPartOfRegularSystemOfParameters_map_ringEquiv (e1.trans e2) h1
  convert h2 using 2 with l
  refine Eq.trans ?_ (congrArg e2 (IsLocalization.ringEquivOfRingEquiv_eq (j := e) (M := P.primeCompl)
    (T := p.primeCompl) (e.map_primeCompl_comap_eq p) (MvPolynomial.C (x l)))).symm
  refine Eq.trans ?_ ((IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) R').commutes _).symm
  exact Subtype.ext (evalEquiv_C hL R (x l)).symm

theorem extendBoundary_isStrictNormalCrossingsPrincipal_of_isLocalOver (hB : ChartAxioms k) (hReg : IsRegularLocalRingOfSnc k) {φ : K →ₐ[k] K'} {θ : Fin j → K'} (hL : IsRationalFunctionExtension φ θ) {W : PointSpace k K}
    (hW : IsNormalVariety W) {π : IdealSheaf k K} (hπ : IsCoherentIdeal W π) {A : Subalgebra k K} {S : Set K} (hGen : IsGeneratedOn A π S)
    {R : Subalgebra k K} (hR : R ∈ spec A) (hRW : R ∈ W) {R' : Subalgebra k K'} (hR' : R' ∈ spec (laurentExtension φ θ A))
    (hlo : IsLocalOver φ R' R) (hG : IsStrictNormalCrossingsPrincipal π R) : IsStrictNormalCrossingsPrincipal (extendBoundary φ S) R' := by
  obtain ⟨_, _, s, x, α, hx, hα, he⟩ := SncPrincipalIffRegularMonomial.exists_regular_monomial_of_isStrictNormalCrossingsPrincipal hReg W π R hW hRW hπ hG
  have hAR : A ≤ R := (hB.spec_iff.1 hR).2.1
  have := isRegularLocalRing_of_isLocalOver hB hL hAR hR' hlo
  refine SncPrincipalIffRegularMonomial.isStrictNormalCrossingsPrincipal_of_regular_monomial _ R' s _ α (isPartOfRegularSystemOfParameters_map_of_isLocalOver hB hL hAR hR' hlo hx) hα ?_
  have e : (((∏ l, (⟨φ (x l), hlo.1 _ (x l).2⟩ : R') ^ α l : R')) : K') =
      φ ((∏ l, x l ^ α l : R) : K) := by
    push_cast; rw [map_prod]; simp only [map_pow]
  rw [e, ← Set.image_singleton]
  have hS := hGen.2 R hR
  refine Set.Subset.antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨y, hy, rfl⟩
    exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.SncExtendBoundary.map_mem_spanIn_image φ hlo.1 (he ▸ hS ▸ Submodule.subset_span hy)
  · rintro _ ⟨y, hy, rfl⟩
    exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.SncExtendBoundary.map_mem_spanIn_image φ hlo.1 (hS ▸ he ▸ Submodule.subset_span hy)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLocus
