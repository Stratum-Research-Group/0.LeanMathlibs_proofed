import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IntegralEquations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.FiniteTypeLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.ValuationNormOfPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.ValuationsOnDomains
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.ValuativeIntegralClosureSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.LocalIntegralClosureTest
open NNReal

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.scaled_integral_equation {R : Type u} [CommRing R] (n : ℕ) (c : ℕ → R) (t y : R) :
    (t * y) ^ n + ∑ i ∈ Finset.range n, (t ^ (n - i) * c (n - i)) * (t * y) ^ i =
      t ^ n * (y ^ n + ∑ i ∈ Finset.range n, c (n - i) * y ^ i) := by
  rw [mul_add, Finset.mul_sum, mul_pow]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := (Finset.mem_range.1 hi).le
  have : t ^ n = t ^ (n - i) * t ^ i := by rw [← pow_add, Nat.sub_add_cancel hi']
  rw [this, mul_pow]; ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.exists_isIntegralOverIdeal_of_localization {A : Type u} [CommRing A] (P : Ideal A) [P.IsPrime] (J : Ideal A) (y : A)
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IsIntegralOverIdeal (J.map (algebraMap A (Localization.AtPrime P))) (algebraMap A (Localization.AtPrime P) y)) :
    ∃ s ∉ P, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IsIntegralOverIdeal J (s * y) := by
  classical
  set B := Localization.AtPrime P
  obtain ⟨n, c, hn, hc, heq⟩ := h
  have hc' : ∀ i, ∃ d ∈ J ^ i, ∃ t ∉ P, c i * algebraMap A B t = algebraMap A B d := by
    intro i
    have := hc i
    rw [← Ideal.map_pow] at this
    obtain ⟨⟨d, t⟩, ht⟩ := (IsLocalization.mem_map_algebraMap_iff P.primeCompl B).1 this
    exact ⟨d, d.2, t, t.2, ht⟩
  choose d hd t ht hdt using hc'
  set T : A := ∏ i ∈ Finset.range (n + 1), t i
  have hT : T ∉ P := by
    intro hmem
    obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.1 hmem
    exact ht i hi
  set e : ℕ → A := fun i => d i * ∏ k ∈ (Finset.range (n + 1)).erase i, t k
  have he : ∀ i ≤ n, algebraMap A B T * c i = algebraMap A B (e i) := by
    intro i hi
    simp only [T, e]
    rw [← Finset.mul_prod_erase _ t (Finset.mem_range.2 (Nat.lt_succ_of_le hi)), map_mul, map_mul,
      mul_comm (algebraMap A B (t i)), mul_assoc, mul_comm (algebraMap A B (t i)), hdt, mul_comm]
  obtain ⟨c', hc'def⟩ : ∃ c' : ℕ → A, c' = fun i => if 1 ≤ i ∧ i ≤ n then T ^ (i - 1) * e i else 0 :=
    ⟨_, rfl⟩
  have hc'J : ∀ i, c' i ∈ J ^ i := by
    intro i
    rw [hc'def]
    dsimp only
    split_ifs
    · exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (hd i))
    · exact Ideal.zero_mem _
  have hc'B : ∀ i ∈ Finset.range n, algebraMap A B (c' (n - i)) = algebraMap A B T ^ (n - i) * c (n - i) := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    rw [hc'def]
    dsimp only
    rw [if_pos ⟨by omega, by omega⟩, map_mul, map_pow, ← he (n - i) (by omega)]
    rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n - i)]
  obtain ⟨x, hxdef⟩ : ∃ x : A, x = (T * y) ^ n + ∑ i ∈ Finset.range n, c' (n - i) * (T * y) ^ i := ⟨_, rfl⟩
  have hx : algebraMap A B x = 0 := by
    have h1 : algebraMap A B x = (algebraMap A B T * algebraMap A B y) ^ n +
        ∑ i ∈ Finset.range n, (algebraMap A B T ^ (n - i) * c (n - i)) *
          (algebraMap A B T * algebraMap A B y) ^ i := by
      rw [hxdef, map_add, map_sum, map_pow, map_mul]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [map_mul, map_pow, map_mul, hc'B i hi]
    rw [h1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.scaled_integral_equation, heq, mul_zero]
  obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl B x).1 hx
  refine ⟨(m : A) * T, P.primeCompl.mul_mem m.2 hT, n, fun i => (m : A) ^ i * c' i, hn,
    fun i => Ideal.mul_mem_left _ _ (hc'J i), ?_⟩
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.scaled_integral_equation n c' (m : A) (T * y)
  rw [← hxdef] at h2
  dsimp only
  rw [mul_assoc, h2]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ, mul_assoc, hm, mul_zero]

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.quotient_mk_mem_maximalIdeal_iff {B : Type u} [CommRing B] [IsLocalRing B] (Q : Ideal B) [hQ : Q.IsPrime]
    [IsLocalRing (B ⧸ Q)] (b : B) :
    Ideal.Quotient.mk Q b ∈ IsLocalRing.maximalIdeal (B ⧸ Q) ↔ b ∈ IsLocalRing.maximalIdeal B := by
  rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff, not_iff_not]
  constructor
  · intro h
    by_contra hb
    obtain ⟨yv, hy⟩ := h.exists_right_inv
    obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective yv
    have h1 : b * y' - 1 ∈ Q := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hy, map_one, sub_self]
    have hQm : Q ≤ IsLocalRing.maximalIdeal B := IsLocalRing.le_maximalIdeal hQ.ne_top
    have hb' : b * y' ∈ IsLocalRing.maximalIdeal B :=
      Ideal.mul_mem_right _ _ ((IsLocalRing.mem_maximalIdeal _).2 hb)
    have h2 := (IsLocalRing.maximalIdeal B).sub_mem hb' (hQm h1)
    rw [sub_sub_cancel] at h2
    exact (IsLocalRing.maximalIdeal.isMaximal B).ne_top ((Ideal.eq_top_iff_one _).2 h2)
  · intro h
    exact h.map _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.comap_mem_minimalPrimes_of_localization {A : Type u} [CommRing A] (P : Ideal A) [P.IsPrime]
    (Q : Ideal (Localization.AtPrime P)) (hQ : Q ∈ minimalPrimes (Localization.AtPrime P)) :
    Q.comap (algebraMap A (Localization.AtPrime P)) ∈ minimalPrimes A := by
  have hQp : Q.IsPrime := hQ.1.1
  refine ⟨⟨Ideal.IsPrime.comap _, bot_le⟩, fun r hr hle => ?_⟩
  have hrp : r.IsPrime := hr.1
  have hQm : Q ≤ IsLocalRing.maximalIdeal (Localization.AtPrime P) := IsLocalRing.le_maximalIdeal hQp.ne_top
  have hrP : r ≤ P := by
    intro x hx
    have := hQm (hle hx)
    rwa [IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P] at this
  have hdis : Disjoint (P.primeCompl : Set A) r :=
    Set.disjoint_left.2 fun x hx hxr => hx (hrP hxr)
  have hmap := IsLocalization.isPrime_of_isPrime_disjoint P.primeCompl (Localization.AtPrime P) r hrp hdis
  have hQr : Q ≤ r.map (algebraMap A (Localization.AtPrime P)) :=
    hQ.2 ⟨hmap, bot_le⟩ (Ideal.map_le_iff_le_comap.2 hle)
  calc Q.comap (algebraMap A (Localization.AtPrime P))
      ≤ (r.map (algebraMap A (Localization.AtPrime P))).comap (algebraMap A (Localization.AtPrime P)) :=
        Ideal.comap_mono hQr
    _ = r := IsLocalization.under_map_of_isPrime_disjoint P.primeCompl _ hrp hdis

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.local_valuative_integral_closure_test (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.LocalValuativeIntegralClosureTest.{u} p := by
  intro A _ _ hA I I' hI' P hP H a ha
  have : IsNoetherianRing A := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.isNoetherianRing_of_isFiniteTypeOverZMod hA
  by_contra hcon
  push Not at hcon
  set B := Localization.AtPrime P
  have hnB : ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IsIntegralOverIdeal (I'.map (algebraMap A B)) (algebraMap A B a) := by
    intro h
    obtain ⟨s, hs, hint⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.exists_isIntegralOverIdeal_of_localization P I' a h
    exact hcon s hs (hI' _ hint)
  have : IsNoetherianRing B := IsLocalization.isNoetherianRing P.primeCompl B inferInstance
  obtain ⟨Q, hQm, hQ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.exists_minimalPrime_not_integralOver_quotient (I'.map (algebraMap A B)) (algebraMap A B a) hnB
  have hQp : Q.IsPrime := hQm.1.1
  have : Nontrivial (B ⧸ Q) := Ideal.Quotient.nontrivial_iff.2 hQp.ne_top
  have : IsLocalRing (B ⧸ Q) := IsLocalRing.of_surjective' (Ideal.Quotient.mk Q) Ideal.Quotient.mk_surjective
  obtain ⟨w, h1, hc, h0, c, hcf, hcI⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.exists_valuation_of_not_isIntegralOverIdeal ((I'.map (algebraMap A B)).map (Ideal.Quotient.mk Q))
    (Ideal.Quotient.mk Q (algebraMap A B a)) hQ
  let φ : A →+* FractionRing (B ⧸ Q) :=
    (algebraMap (B ⧸ Q) (FractionRing (B ⧸ Q))).comp ((Ideal.Quotient.mk Q).comp (algebraMap A B))
  let wA : Valuation A ℝ≥0 := w.comap φ
  have hw1 : ∀ x, wA x ≤ 1 := fun x => h1 _
  have hcen : ∀ x, wA x < 1 ↔ x ∈ P := by
    intro x
    show w (algebraMap (B ⧸ Q) _ (Ideal.Quotient.mk Q (algebraMap A B x))) < 1 ↔ _
    rw [hc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.quotient_mk_mem_maximalIdeal_iff, IsLocalization.AtPrime.to_map_mem_maximal_iff B P]
  have hsupp : wA.supp ∈ minimalPrimes A := by
    have hs : wA.supp = Q.comap (algebraMap A B) := by
      ext x
      rw [Valuation.mem_supp_iff, Ideal.mem_comap]
      show w (algebraMap (B ⧸ Q) _ (Ideal.Quotient.mk Q (algebraMap A B x))) = 0 ↔ _
      constructor
      · intro h
        have h' := h0 _ h
        rwa [map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem] at h'
      · intro h
        rw [Ideal.Quotient.eq_zero_iff_mem.2 h, map_zero, map_zero]
    rw [hs]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.comap_mem_minimalPrimes_of_localization P Q hQm
  have hle := H wA hw1 hsupp hcen
  have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.valuationNorm wA I' ≤ c := by
    refine csSup_le ⟨_, 0, I'.zero_mem, rfl⟩ ?_
    rintro _ ⟨b, hb, rfl⟩
    exact_mod_cast hcI _ (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hb))
  have h3 : (wA a : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.valuationNorm wA I := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.le_valuationNorm hw1 ha
  have h4 : (c : ℝ) < wA a := by exact_mod_cast hcf
  linarith

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.LocalIntegralClosureTest
