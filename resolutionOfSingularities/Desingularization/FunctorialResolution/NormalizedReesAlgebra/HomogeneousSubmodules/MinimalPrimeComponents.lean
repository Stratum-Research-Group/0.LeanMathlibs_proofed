import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.MinimalPrimeComponents
universe u

section

open MvPolynomial

variable {A : Type u} [CommRing A]

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.eq_zero_of_mem_all_minimalPrimes [IsReduced A] {c : A} (h : ∀ q ∈ minimalPrimes A, c ∈ q) : c = 0 := by
  have h1 : c ∈ sInf (minimalPrimes A) := Ideal.mem_sInf.mpr fun q hq => h q hq
  rw [minimalPrimes, Ideal.sInf_minimalPrimes] at h1
  refine h1.elim fun n hn => ?_
  exact IsReduced.eq_zero c ⟨n, Ideal.mem_bot.mp hn⟩

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.exists_separating_element_of_minimalPrime [IsNoetherianRing A] {p : Ideal A} (hp : p ∈ minimalPrimes A) :
    ∃ s : A, s ∉ p ∧ ∀ q ∈ minimalPrimes A, q ≠ p → s ∈ q := by
  classical
  have H : ∀ q : Ideal A, ∃ t : A, q ∈ minimalPrimes A → q ≠ p → t ∈ q ∧ t ∉ p := by
    intro q
    by_cases hq : q ∈ minimalPrimes A ∧ q ≠ p
    · have hnle : ¬ q ≤ p := fun hle => hq.2 (le_antisymm hle (hp.2 ⟨hq.1.1.1, bot_le⟩ hle))
      refine (SetLike.not_le_iff_exists.mp hnle).elim fun t ht => ⟨t, fun _ _ => ht⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hq⟩
  choose t ht using H
  have : p.IsPrime := hp.1.1
  let T := (minimalPrimes.finite_of_isNoetherianRing A).toFinset.erase p
  refine ⟨∏ q ∈ T, t q, fun hmem => ?_, fun q hq hqp => ?_⟩
  · refine (Ideal.IsPrime.prod_mem_iff.mp hmem).elim fun q hq => ?_
    have hq1 := Finset.mem_erase.mp hq.1
    exact (ht q ((Set.Finite.mem_toFinset _).mp hq1.2) hq1.1).2 hq.2
  · have hqT : q ∈ T := Finset.mem_erase.mpr ⟨hqp, (Set.Finite.mem_toFinset _).mpr hq⟩
    refine (Finset.dvd_prod_of_mem t hqT).elim fun c hc => ?_
    rw [hc]; exact Ideal.mul_mem_right _ _ (ht q hq hqp).1

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.mul_eq_zero_of_mem_other_minimalPrimes [IsReduced A] {p : Ideal A} {s : A} (hs : ∀ q ∈ minimalPrimes A, q ≠ p → s ∈ q) {c : A}
    (hc : c ∈ p) : s * c = 0 :=
  _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.eq_zero_of_mem_all_minimalPrimes fun q hq => by
    by_cases h : q = p
    · rw [h]; exact Ideal.mul_mem_left _ _ hc
    · exact Ideal.mul_mem_right _ _ (hs q hq h)

variable (r : ℕ)

abbrev _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.MinimalPrimeFractionField (p : Ideal A) : Type u := FractionRing (MvPolynomial (Fin r) (FractionRing (A ⧸ p)))

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.toFractionRingQuotient (p : Ideal A) : A →+* FractionRing (A ⧸ p) :=
  (algebraMap (A ⧸ p) (FractionRing (A ⧸ p))).comp (Ideal.Quotient.mk p)

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.mapFractionRingQuotient (p : Ideal A) : MvPolynomial (Fin r) A →+* MvPolynomial (Fin r) (FractionRing (A ⧸ p)) :=
  MvPolynomial.map (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.toFractionRingQuotient p)

variable {r}

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.toFractionRingQuotient_eq_zero_iff {p : Ideal A} [p.IsPrime] {c : A} : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.toFractionRingQuotient p c = 0 ↔ c ∈ p := by
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.toFractionRingQuotient, RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.mapFractionRingQuotient_eq_zero_iff {p : Ideal A} [p.IsPrime] {h : MvPolynomial (Fin r) A} :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.mapFractionRingQuotient r p h = 0 ↔ ∀ n, coeff n h ∈ p := by
  constructor
  · intro h0 n
    have := congrArg (coeff n) h0
    rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.mapFractionRingQuotient, coeff_map, MvPolynomial.coeff_zero_apply] at this
    exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.toFractionRingQuotient_eq_zero_iff.mp this
  · intro hc
    ext n
    rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.mapFractionRingQuotient, coeff_map, MvPolynomial.coeff_zero_apply]
    exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.toFractionRingQuotient_eq_zero_iff.mpr (hc n)

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.mapFractionRingQuotient_ne_zero_of_mem_nonZeroDivisors [IsNoetherianRing A] [IsReduced A] {p : Ideal A} (hp : p ∈ minimalPrimes A)
    {y : MvPolynomial (Fin r) A} (hy : y ∈ nonZeroDivisors (MvPolynomial (Fin r) A)) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.mapFractionRingQuotient r p y ≠ 0 := by
  have : p.IsPrime := hp.1.1
  intro h0
  have hc := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.mapFractionRingQuotient_eq_zero_iff.mp h0
  refine (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.exists_separating_element_of_minimalPrime hp).elim fun s hs => ?_
  have h1 : C s * y = 0 := by
    ext n
    rw [coeff_C_mul, MvPolynomial.coeff_zero_apply]
    exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.mul_eq_zero_of_mem_other_minimalPrimes hs.2 (hc n)
  have h2 := mem_nonZeroDivisors_iff_right.mp hy _ h1
  rw [C_eq_zero] at h2
  exact hs.1 (h2 ▸ p.zero_mem)

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.toMinimalPrimeFractionField [IsNoetherianRing A] [IsReduced A] {p : Ideal A} (hp : p ∈ minimalPrimes A) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.MinimalPrimeFractionField r p :=
  IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin r) A))
    (g := (algebraMap (MvPolynomial (Fin r) (FractionRing (A ⧸ p))) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.MinimalPrimeFractionField r p)).comp (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.mapFractionRingQuotient r p)) (fun y => by
      have : p.IsPrime := hp.1.1
      rw [RingHom.comp_apply, isUnit_iff_ne_zero]
      exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.mapFractionRingQuotient_ne_zero_of_mem_nonZeroDivisors hp y.2))

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.toMinimalPrimeFractionField_algebraMap [IsNoetherianRing A] [IsReduced A] {p : Ideal A} (hp : p ∈ minimalPrimes A)
    (h : MvPolynomial (Fin r) A) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.toMinimalPrimeFractionField hp (algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) h) =
      algebraMap (MvPolynomial (Fin r) (FractionRing (A ⧸ p))) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.MinimalPrimeFractionField r p) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.mapFractionRingQuotient r p h) :=
  IsLocalization.lift_eq _ _

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.exists_mul_sub_polynomial_eq_zero_at_minimalPrime [IsNoetherianRing A] [IsReduced A] {p : Ideal A} (hp : p ∈ minimalPrimes A) {x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r}
    (hx : IsIntegral (MvPolynomial (Fin r) A) x) :
    ∃ e : A, ∃ f : MvPolynomial (Fin r) A, e ∉ p ∧
      _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.toMinimalPrimeFractionField hp (algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (C e) * x - algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) f) = 0 := by
  have : p.IsPrime := hp.1.1
  have h1 : IsIntegral (MvPolynomial (Fin r) (FractionRing (A ⧸ p))) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.toMinimalPrimeFractionField hp x) :=
    IsIntegral.map_of_comp_eq (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.mapFractionRingQuotient r p) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.toMinimalPrimeFractionField hp) (IsLocalization.lift_comp _).symm hx
  let B := MvPolynomial (Fin r) (FractionRing (A ⧸ p))
  letI : IsDomain B := inferInstanceAs (IsDomain (MvPolynomial (Fin r) (FractionRing (A ⧸ p))))
  letI : IsIntegrallyClosed B := inferInstanceAs (IsIntegrallyClosed (MvPolynomial (Fin r) (FractionRing (A ⧸ p))))
  obtain ⟨g, hg⟩ := (IsIntegrallyClosed.isIntegral_iff (R := B) (K := FractionRing B)).mp h1
  refine (IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (A ⧸ p)) g.coeffs).elim
    fun b hb => ?_
  have hint : ∀ n, IsLocalization.IsInteger (A ⧸ p) ((b : A ⧸ p) • coeff n g) := by
    intro n
    by_cases h : coeff n g = 0
    · rw [h, smul_zero]; exact IsLocalization.isInteger_zero
    · exact hb _ (mem_coeffs_iff.mpr ⟨n, mem_support_iff.mpr h, rfl⟩)
  have hrange : C (algebraMap (A ⧸ p) (FractionRing (A ⧸ p)) b) * g ∈
      Set.range (MvPolynomial.map (σ := Fin r) (algebraMap (A ⧸ p) (FractionRing (A ⧸ p)))) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    rw [Finset.mem_coe, mem_coeffs_iff] at hc
    refine hc.elim fun n hn => ?_
    rw [hn.2, coeff_C_mul, ← Algebra.smul_def]
    exact hint n
  refine hrange.elim fun g' hg' => ?_
  refine (MvPolynomial.map_surjective (σ := Fin r) _ (Ideal.Quotient.mk_surjective (I := p)) g').elim
    fun f hf => ?_
  refine (Ideal.Quotient.mk_surjective (b : A ⧸ p)).elim fun e he => ?_
  refine ⟨e, f, fun hep => ?_, ?_⟩
  · have h0 : (b : A ⧸ p) = 0 := by rw [← he]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hep
    exact nonZeroDivisors.coe_ne_zero b h0
  · have h2 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.mapFractionRingQuotient r p f = C (algebraMap (A ⧸ p) (FractionRing (A ⧸ p)) b) * g := by
      rw [← hg', ← hf, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.mapFractionRingQuotient, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.toFractionRingQuotient, map_map]
    have h3 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.mapFractionRingQuotient r p (C e) = C (algebraMap (A ⧸ p) (FractionRing (A ⧸ p)) b) := by
      rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.mapFractionRingQuotient, map_C, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.toFractionRingQuotient, RingHom.comp_apply, he]
    rw [RingHom.map_sub, map_mul, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.toMinimalPrimeFractionField_algebraMap, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.toMinimalPrimeFractionField_algebraMap, ← hg, ← map_mul, ← RingHom.map_sub, h2, h3, sub_self, map_zero]

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.exists_nonZeroDivisor_mul_eq_polynomial_of_isIntegral [IsNoetherianRing A] [IsReduced A] {x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r}
    (hx : IsIntegral (MvPolynomial (Fin r) A) x) :
    ∃ e ∈ nonZeroDivisors A, ∃ f : MvPolynomial (Fin r) A,
      algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (C e) * x = algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) f := by
  classical
  have H : ∀ p : Ideal A, ∃ s e : A, ∃ f : MvPolynomial (Fin r) A, ∀ hp : p ∈ minimalPrimes A,
      s ∉ p ∧ (∀ q ∈ minimalPrimes A, q ≠ p → s ∈ q) ∧ e ∉ p ∧
      _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.toMinimalPrimeFractionField hp (algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (C e) * x - algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) f) = 0 := by
    intro p
    by_cases hp : p ∈ minimalPrimes A
    · refine (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.exists_separating_element_of_minimalPrime hp).elim fun s hs => (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.exists_mul_sub_polynomial_eq_zero_at_minimalPrime hp hx).elim fun e he => he.elim fun f hf =>
        ⟨s, e, f, fun _ => ⟨hs.1, hs.2, hf.1, hf.2⟩⟩
    · exact ⟨0, 0, 0, fun h => absurd h hp⟩
  choose s e f hsef using H
  let P := (minimalPrimes.finite_of_isNoetherianRing A).toFinset
  have hdiff : algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (C (∑ p ∈ P, s p * e p)) * x -
      algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (∑ p ∈ P, C (s p) * f p) =
      ∑ p ∈ P, algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (C (s p)) *
        (algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (C (e p)) * x - algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (f p)) := by
    simp only [map_sum, map_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, mul_sub, mul_assoc]
  have hkill : ∀ q (hq : q ∈ minimalPrimes A), _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.toMinimalPrimeFractionField hq (∑ p ∈ P, algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (C (s p)) *
        (algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (C (e p)) * x - algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (f p))) = 0 := by
    intro q hq
    have : q.IsPrime := hq.1.1
    rw [map_sum]
    refine Finset.sum_eq_zero fun p hpP => ?_
    rw [map_mul]
    by_cases hpq : p = q
    · subst hpq; rw [(hsef p hq).2.2.2, mul_zero]
    · have hp := (Set.Finite.mem_toFinset _).mp hpP
      rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.toMinimalPrimeFractionField_algebraMap, (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.mapFractionRingQuotient_eq_zero_iff (p := q)).mpr ?_, map_zero, zero_mul]
      intro n; rw [coeff_C]; split_ifs
      · exact (hsef p hp).2.1 q hq (Ne.symm hpq)
      · exact q.zero_mem
  have hinj : ∀ z : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r, (∀ q (hq : q ∈ minimalPrimes A), _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.toMinimalPrimeFractionField hq z = 0) → z = 0 := by
    intro z hz
    refine (IsLocalization.surj (nonZeroDivisors (MvPolynomial (Fin r) A)) z).elim fun hy hzy => ?_
    have hh : hy.1 = 0 := by
      ext n
      rw [MvPolynomial.coeff_zero_apply]
      refine _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.eq_zero_of_mem_all_minimalPrimes fun q hq => ?_
      have : q.IsPrime := hq.1.1
      have h2 := congrArg (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.toMinimalPrimeFractionField hq) hzy
      rw [map_mul, hz q hq, zero_mul, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.toMinimalPrimeFractionField_algebraMap, eq_comm, map_eq_zero_iff _ (IsFractionRing.injective _ _)] at h2
      exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.mapFractionRingQuotient_eq_zero_iff.mp h2 n
    rw [hh, map_zero] at hzy
    exact (IsLocalization.map_units (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) hy.2).mul_left_eq_zero.mp hzy
  have hE : ∀ q ∈ minimalPrimes A, (∑ p ∈ P, s p * e p) ∉ q := by
    intro q hq hmem
    have : q.IsPrime := hq.1.1
    have hqP : q ∈ P := (Set.Finite.mem_toFinset _).mpr hq
    rw [← Finset.add_sum_erase P _ hqP] at hmem
    have hrest : ∑ p ∈ P.erase q, s p * e p ∈ q := Ideal.sum_mem _ fun p hp =>
      Ideal.mul_mem_right _ _ ((hsef p ((Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hp))).2.1 q hq
        (Finset.ne_of_mem_erase hp).symm)
    have h1 := (Submodule.add_mem_iff_left _ hrest).mp hmem
    rcases this.mem_or_mem h1 with h | h
    · exact (hsef q hq).1 h
    · exact (hsef q hq).2.2.1 h
  refine ⟨∑ p ∈ P, s p * e p, mem_nonZeroDivisors_iff_right.mpr fun a ha => _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.eq_zero_of_mem_all_minimalPrimes fun q hq => ?_,
    ∑ p ∈ P, C (s p) * f p, ?_⟩
  · have : q.IsPrime := hq.1.1
    have hm : a * (∑ p ∈ P, s p * e p) ∈ q := by rw [ha]; exact q.zero_mem
    exact (this.mem_or_mem hm).resolve_right (hE q hq)
  · exact sub_eq_zero.mp (hinj _ fun q hq => by rw [hdiff]; exact hkill q hq)

end

end Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.MinimalPrimeComponents
