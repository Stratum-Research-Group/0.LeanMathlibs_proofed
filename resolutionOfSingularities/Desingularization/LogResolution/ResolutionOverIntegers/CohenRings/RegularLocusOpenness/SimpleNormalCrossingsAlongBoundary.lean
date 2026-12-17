import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedTiltOfChartRing
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.PrincipalSncRegularMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.MonomialExponents
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.RegularParametersCotangent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc IsLocalRing
universe u

theorem sncAlongOfBoundarySnc {Λ : Type u} [CommRing Λ] (hB : ChartAxioms Λ) (hI : IdealSheafProperties Λ) (hReg : IsRegularLocalRingOfSnc Λ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart.SncAlongOfBoundarySnc Λ := by
  intro K _ _ _ n r F AA α X hA hX hα hsnc hπ hpr hinj Q hQ
  classical
  have hRA : localizationAt AA Q ∈ spec AA := ⟨Q, hQ, rfl⟩
  have hR : localizationAt AA Q ∈ F.X := hX ▸ hRA
  set R := localizationAt AA Q
  have hle : AA ≤ R := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt AA Q
  have hidl : IsCoherentIdeal F.X (pullback F.X F.π) := fun A h1 h2 => by
    obtain ⟨S, s1, s2, s3, s4⟩ := F.idl A h1 h2
    exact ⟨S, s1, s2, s3, fun R' h => (hI.pull_self F.var F.idl (h2 h)).trans (s4 R' h)⟩
  obtain ⟨_, _, s, x, β, hx, hβ, he⟩ := SncPrincipalIffRegularMonomial.exists_regular_monomial_of_isStrictNormalCrossingsPrincipal hReg F.X _ R F.var hR hidl (hsnc R hR)
  let _ : Algebra AA R := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have : IsLocalization.AtPrime R Q := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalization_atPrime_localizationAt hQ hle
  let E := (IsLocalization.algEquiv Q.primeCompl R (Localization.AtPrime Q)).toRingEquiv
  refine ⟨.of_ringEquiv E, fun m ι hι hm => ?_⟩
  obtain ⟨hp, -⟩ := SncPrincipalIffRegularMonomial.prime_and_not_dvd_of_isPartOfRegularSystemOfParameters x hx
  have hg : Associated (∏ i, algebraMap AA R (X i) ^ α i) (∏ l, x l ^ β l) := by
    have e0 : ((∏ i, algebraMap AA R (X i) ^ α i : R) : K) = ∏ i, ((X i : AA) : K) ^ α i := by
      push_cast; rfl
    have e := (hπ R hR).symm.trans he
    rw [← e0] at e
    have d : ∀ a b : R, spanIn R {(a : K)} = spanIn R {(b : K)} → b ∣ a := fun a b h => by
      obtain ⟨t, ht⟩ := SncPrincipalIffRegularMonomial.mem_spanIn_singleton.1
        (h ▸ Submodule.subset_span rfl : (a : K) ∈ spanIn R {(b : K)})
      exact ⟨t, Subtype.ext (ht.trans (mul_comm _ _))⟩
    exact associated_of_dvd_dvd (d _ _ e.symm) (d _ _ e)
  have hdis : ∀ i, X i ∈ Q → Disjoint (Q.primeCompl : Set AA) (Ideal.span {X i} : Ideal AA) :=
    fun i hi => Set.disjoint_left.2 fun a ha h => ha ((Ideal.span_singleton_le_iff_mem Q).2 hi h)
  have hex : ∀ i, X i ∈ Q → ∃ l, Associated (algebraMap AA R (X i)) (x l) := fun i hi => by
    have hd : algebraMap AA R (X i) ∣ ∏ l, x l ^ β l :=
      ((dvd_pow_self _ (by have := hα i; omega)).trans
        (Finset.dvd_prod_of_mem (fun i => algebraMap AA R (X i) ^ α i) (Finset.mem_univ i))).trans hg.dvd
    have h0 : algebraMap AA R (X i) ≠ 0 := fun h =>
      Finset.prod_ne_zero_iff.2 (fun l _ => pow_ne_zero (β l) (hp l).ne_zero) (zero_dvd_iff.1 (h ▸ hd))
    have hP := IsLocalization.isPrime_of_isPrime_disjoint Q.primeCompl R _ (hpr i) (hdis i hi)
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_prime h0] at hP
    obtain ⟨l, -, hl⟩ := (hP.dvd_finsetProd_iff _).1 hd
    exact ⟨l, hP.associated_of_dvd (hp l) (hP.dvd_of_dvd_pow hl)⟩
  choose e he using fun l => hex (ι l) (hm l)
  have hei : Function.Injective e := fun l l' h => hι (hinj _ _ (by
    have h1 : (Ideal.span {X (ι l)}).map (algebraMap AA R) =
        (Ideal.span {X (ι l')}).map (algebraMap AA R) := by
      rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
        Ideal.span_singleton_eq_span_singleton]
      exact (he l).trans (h ▸ (he l').symm)
    rw [← IsLocalization.under_map_of_isPrime_disjoint Q.primeCompl R (hpr _) (hdis _ (hm l)), h1,
      IsLocalization.under_map_of_isPrime_disjoint Q.primeCompl R (hpr _) (hdis _ (hm l'))]))
  choose w hw using fun l => (he l).symm
  obtain ⟨h1, h2⟩ := (GradedChartRing.isPartOfRegularSystemOfParameters_iff x).1 hx
  have h3 : IsPartOfRegularSystemOfParameters fun l => algebraMap AA R (X (ι l)) := by
    refine (GradedChartRing.isPartOfRegularSystemOfParameters_iff _).2 ⟨fun l => hw l ▸ Ideal.mul_mem_right _ _ (h1 _), fun c hc l => ?_⟩
    have := h2 (Function.extend e (fun l => c l * w l) 0) (by
      convert hc using 1
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)) fun j _ hj => by
        rw [Function.extend_apply' _ _ _ (by simpa using hj), Pi.zero_apply, zero_mul],
        Finset.sum_image fun _ _ _ _ h => hei h]
      exact Finset.sum_congr rfl fun l _ => by rw [hei.extend_apply, ← hw l]; ring) (e l)
    rw [hei.extend_apply] at this
    exact ((maximalIdeal.isMaximal R).isPrime.mem_or_mem this).resolve_right fun h => h (w l).isUnit
  have h4 := (GradedChartRing.isPartOfRegularSystemOfParameters_iff _).1 (GradedChartRing.isPartOfRegularSystemOfParameters_map_ringEquiv E h3)
  have e4 : ∀ l, E (algebraMap AA R (X (ι l))) = algebraMap AA (Localization.AtPrime Q) (X (ι l)) :=
    fun l => (IsLocalization.algEquiv Q.primeCompl R (Localization.AtPrime Q)).commutes _
  simp only [e4] at h4
  exact h4

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity
