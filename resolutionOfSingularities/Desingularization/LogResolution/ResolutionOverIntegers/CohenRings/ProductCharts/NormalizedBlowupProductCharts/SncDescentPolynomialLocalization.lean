import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.RadicalSpanProdPow
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

namespace AscendingCharts.BlowupProjection.ProductChartBlowup

open IsLocalRing
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas (PolynomialLocalization polynomialLocalizationIsRegularIff polynomialLocalizationPreservesPrimes polynomialLocalizationIsPrincipalIff)

universe u

namespace RegularParameterDescent

theorem radical_span_prod_pow_eq {R : Type*} [CommRing R] {s : ℕ} (t : Fin s → R) (α : Fin s → ℕ) (hα : ∀ l, 1 ≤ α l) :
    (Ideal.span {∏ l, t l ^ α l}).radical = (Ideal.span {∏ l, t l}).radical := by
  classical
  apply le_antisymm
  · refine Ideal.radical_mono ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton.2 ?_))
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun l _ => dvd_pow_self (t l) (by have := hα l; omega))
  · refine (Ideal.radical_le_radical_iff).2 ((Ideal.span_singleton_le_iff_mem _).2 ⟨∑ l, α l, ?_⟩)
    refine Ideal.mem_span_singleton.2 ?_
    rw [← Finset.prod_pow]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun l _ =>
      pow_dvd_pow (t l) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)))

theorem comap_maximalIdeal_polynomialLocalization (R : Type u) [CommRing R] [IsLocalRing R] (N : ℕ) (P : Ideal (MvPolynomial (Fin N) R)) [P.IsPrime]
    (hP : P.comap MvPolynomial.C = maximalIdeal R) :
    (maximalIdeal (PolynomialLocalization R N P)).comap (algebraMap R (PolynomialLocalization R N P)) = maximalIdeal R := by
  have h1 : (maximalIdeal (PolynomialLocalization R N P)).comap (algebraMap (MvPolynomial (Fin N) R) (PolynomialLocalization R N P)) = P :=
    IsLocalization.AtPrime.under_maximalIdeal (PolynomialLocalization R N P) P
  rw [IsScalarTower.algebraMap_eq R (MvPolynomial (Fin N) R) (PolynomialLocalization R N P), ← Ideal.comap_comap, h1,
    MvPolynomial.algebraMap_eq, hP]

end RegularParameterDescent

theorem isRegularLocalRing_and_span_eq_prod_pow (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (N : ℕ)
    (P : Ideal (MvPolynomial (Fin N) R)) [P.IsPrime] (hP : P.comap MvPolynomial.C = maximalIdeal R)
    (hB : IsRegularLocalRing (PolynomialLocalization R N P)) (g : R) {s : ℕ} (x : Fin s → PolynomialLocalization R N P) (hx : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters x)
    (hrad : (Ideal.span {algebraMap R (PolynomialLocalization R N P) g}).radical = (Ideal.span {∏ l, x l}).radical) :
    IsRegularLocalRing R ∧ ∃ (t : Fin s → R) (α : Fin s → ℕ), Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters t ∧ (∀ l, 1 ≤ α l) ∧
      Ideal.span {g} = Ideal.span {∏ l, t l ^ α l} := by
  refine ⟨(polynomialLocalizationIsRegularIff R N P hP).2 hB, ?_⟩
  obtain ⟨hpr, hcm⟩ := polynomialLocalizationPreservesPrimes R N P hP
  exact RegularParameterDescent.exists_span_eq_prod_pow_of_map_radical_eq (algebraMap R (PolynomialLocalization R N P)) (RegularParameterDescent.comap_maximalIdeal_polynomialLocalization R N P hP) hpr hcm
    (fun I h => (polynomialLocalizationIsPrincipalIff R N P hP I).2 h) g x hx hrad

theorem sncDescendsFromPolynomialLocalization : SncDescendsFromPolynomialLocalization.{u} := by
  intro R _ _ _ N P _ hP hB g s x hx hrad
  obtain ⟨hR, t, α, ht, hα, hsp⟩ := isRegularLocalRing_and_span_eq_prod_pow R N P hP hB g x hx hrad
  exact ⟨hR, s, t, ht, by rw [hsp, RegularParameterDescent.radical_span_prod_pow_eq t α hα]⟩

end AscendingCharts.BlowupProjection.ProductChartBlowup

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
