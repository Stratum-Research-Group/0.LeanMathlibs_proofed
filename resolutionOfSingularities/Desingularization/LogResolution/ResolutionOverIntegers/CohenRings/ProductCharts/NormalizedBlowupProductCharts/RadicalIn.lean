import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.RadicalRegularParameters
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.EvalVarsPolynomialLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.PolynomialLocalizationDescentConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.RegularParametersComap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.PartOfRegularParametersAscent
import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.RegularLocalizationPolynomial
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.PolynomialLocalizationProperties
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.PolynomialLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.RegularParametersLocalizationAway
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization

namespace SimpleNormalCrossingsPolynomialLocalization
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupLocal.SimpleNormalCrossingsLocalRing

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas IsLocalRing

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mem_radicalIn_iff {R : Subalgebra k K} {S : Set K} (hS : S ⊆ R) (h : K) :
    h ∈ radicalIn R S ↔ ∃ hh : h ∈ R, (⟨h, hh⟩ : R) ∈ (Ideal.span (Subtype.val ⁻¹' S : Set R)).radical := by
  have himg : Subtype.val '' (Subtype.val ⁻¹' S : Set R) = S :=
    Set.image_preimage_eq_of_subset (fun x hx => ⟨⟨x, hS hx⟩, rfl⟩)
  constructor
  · rintro ⟨hh, n, hn⟩
    refine ⟨hh, n, ?_⟩
    rw [mem_ideal_span_iff_mem_spanIn, himg]
    simpa using hn
  · rintro ⟨hh, n, hn⟩
    rw [mem_ideal_span_iff_mem_spanIn, himg] at hn
    exact ⟨hh, n, by simpa using hn⟩

theorem radicalIn_eq_iff {R : Subalgebra k K} {S T : Set K} (hS : S ⊆ R) (hT : T ⊆ R) :
    radicalIn R S = radicalIn R T ↔
      (Ideal.span (Subtype.val ⁻¹' S : Set R)).radical = (Ideal.span (Subtype.val ⁻¹' T : Set R)).radical := by
  constructor
  · intro h
    ext t
    have e1 := mem_radicalIn_iff hS (t : K)
    have e2 := mem_radicalIn_iff hT (t : K)
    rw [h] at e1
    constructor
    · intro ht
      obtain ⟨_, h2⟩ := e2.1 (e1.2 ⟨t.2, ht⟩)
      exact h2
    · intro ht
      obtain ⟨_, h2⟩ := e1.1 (e2.2 ⟨t.2, ht⟩)
      exact h2
  · intro h
    ext g
    rw [mem_radicalIn_iff hS, mem_radicalIn_iff hT, h]

theorem preimage_val_singleton {R : Subalgebra k K} (g : R) : (Subtype.val ⁻¹' {(g : K)} : Set R) = {g} := by
  ext t
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  exact ⟨fun h => Subtype.ext h, fun h => h ▸ rfl⟩

theorem singleton_subset {R : Subalgebra k K} (g : R) : ({(g : K)} : Set K) ⊆ R :=
  Set.singleton_subset_iff.2 g.2

end

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K']

theorem span_preimage_eq_map_of_eq_spanIn_image (ι : K →ₐ[Λ] K') (R : Subalgebra Λ K) (R' : Subalgebra Λ K') (f : R →+* R')
    (hf : ∀ r, ((f r : R') : K') = ι r) (S : Set K) (hS : S ⊆ R) (T : Set K') (hT : T = spanIn R' (ι '' S)) :
    T ⊆ R' ∧ Ideal.span (Subtype.val ⁻¹' T : Set R') = (Ideal.span (Subtype.val ⁻¹' S : Set R)).map f := by
  subst hT
  have hιS : ι '' S ⊆ R' := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← hf ⟨x, hS hx⟩]
    exact (f _).2
  have hTR : spanIn R' (ι '' S) ⊆ R' := spanIn_subset hιS
  refine ⟨hTR, ?_⟩
  have himT : Subtype.val '' (Subtype.val ⁻¹' (spanIn R' (ι '' S)) : Set R') = spanIn R' (ι '' S) :=
    Set.image_preimage_eq_of_subset (fun x hx => ⟨⟨x, hTR hx⟩, rfl⟩)
  have himS : Subtype.val '' (f '' (Subtype.val ⁻¹' S : Set R)) = ι '' S := by
    rw [Set.image_image]
    ext y
    simp only [Set.mem_image, Set.mem_preimage, hf]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hS hx⟩, hx, rfl⟩
  ext t
  rw [Ideal.map_span, mem_ideal_span_iff_mem_spanIn, mem_ideal_span_iff_mem_spanIn, himT, himS]
  unfold spanIn
  simp

theorem exists_ringHom_properties_of_polynomialLocalization (ι : K →ₐ[Λ] K') (R : Subalgebra Λ K) (R' : Subalgebra Λ K') {N : ℕ} (z : Fin N → K')
    (Q : Ideal (Algebra.adjoin Λ (ι '' (R : Set K) ∪ Set.range z))) [IsNoetherianRing R] [IsLocalRing R]
    (hz : AlgebraicIndependent ι.toRingHom.fieldRange z) (hQ : Q.IsPrime)
    (hR' : R' = localizationAt (Algebra.adjoin Λ (ι '' (R : Set K) ∪ Set.range z)) Q) (hcom : R'.comap ι = R) :
    ∃ (_ : IsLocalRing R') (_ : IsNoetherianRing R') (f : R →+* R'), (∀ r, ((f r : R') : K') = ι r) ∧
      (IsRegularLocalRing R ↔ IsRegularLocalRing R') ∧
      (maximalIdeal R').comap f = maximalIdeal R ∧
      (∀ Q : Ideal R, Q.IsPrime → (Q.map f).IsPrime) ∧ (∀ I : Ideal R, (I.map f).comap f = I) ∧
      (∀ I : Ideal R, (I.map f).IsPrincipal → I.IsPrincipal) ∧
      (IsRegularLocalRing R → ∀ {s : ℕ} (x : Fin s → R), IsPartOfRegularSystemOfParameters x → IsPartOfRegularSystemOfParameters (fun l => f (x l))) := by
  obtain ⟨P, hPp, φ, hP, hφ⟩ := exists_ringEquiv_polynomialLocalization_of_algebraicIndependent ι R R' z Q hz hQ hR' hcom
  have hL' : IsLocalRing R' := φ.isLocalRing
  have hN' : IsNoetherianRing (PolynomialLocalization R N P) := IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  have hN'' : IsNoetherianRing R' := isNoetherianRing_of_ringEquiv _ φ
  let f : R →+* R' := (φ : PolynomialLocalization R N P →+* R').comp (algebraMap R (PolynomialLocalization R N P))
  refine ⟨hL', hN'', f, fun r => hφ r, ⟨fun h => ?_, fun h => ?_⟩,
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AscendingCharts.BlowupProjection.ProductChartBlowup.RegularParameterDescent.comap_maximalIdeal_eq_of_comap_maximalIdeal_eq _ φ f rfl (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AscendingCharts.BlowupProjection.ProductChartBlowup.RegularParameterDescent.comap_maximalIdeal_polynomialLocalization R N P hP),
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AscendingCharts.BlowupProjection.ProductChartBlowup.RegularParameterDescent.isPrime_map_of_isPrime_map _ φ f rfl (polynomialLocalizationPreservesPrimes R N P hP).1,
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AscendingCharts.BlowupProjection.ProductChartBlowup.RegularParameterDescent.comap_map_eq_of_comap_map_eq _ φ f rfl (polynomialLocalizationPreservesPrimes R N P hP).2,
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AscendingCharts.BlowupProjection.ProductChartBlowup.RegularParameterDescent.isPrincipal_of_map_isPrincipal_of_forall _ φ f rfl (fun I h => (polynomialLocalizationIsPrincipalIff R N P hP I).2 h), fun h s x hx => ?_⟩
  · have := (polynomialLocalizationIsRegularIff R N P hP).1 h
    exact IsRegularLocalRing.of_ringEquiv φ
  · have : IsRegularLocalRing (PolynomialLocalization R N P) := IsRegularLocalRing.of_ringEquiv φ.symm
    exact (polynomialLocalizationIsRegularIff R N P hP).2 this
  · have h1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AscendingCharts.BlowupProjection.ProductChartBlowup.regularParametersAscendToPolynomialLocalization R N P hP x hx
    exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.isPartOfRegularSystemOfParameters_map_ringEquiv φ h1

end

end SimpleNormalCrossingsPolynomialLocalization

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization
