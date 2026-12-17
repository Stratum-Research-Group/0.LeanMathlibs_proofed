import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.FiniteTypeLogResolutionDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.StalkGeneralizations.UniqueFactorizationOfRegularRing
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.StrictNormalCrossingsStalk
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.UnitMulMonomial
open IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.SimpleNormalCrossingsComparison

theorem prime_of_isRegularParameterSystem {R : Type*} [CommRing R] [IsRegularLocalRing R] {n : ℕ} (r : Fin n → R)
    (h : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem R n r) (k : Fin n) : Prime (r k) := by
  have hm : r k ∈ maximalIdeal R := h.1 ▸ Ideal.subset_span ⟨k, rfl⟩
  refine Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.PrimeCoordinateFactorization.prime_of_mem_maximalIdeal_of_notMem_sq hm ?_
  intro hsq
  have hI := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.OpennessOfStrictNormalCrossingsLocus.linearIndependentCotangent_of_isRegularParameterSystem r h
  have h1 := hI.2 (Pi.single k 1) (by
    rw [Finset.sum_eq_single k]
    · simpa using hsq
    · intro b _ hb
      simp [hb]
    · simp) k
  simp at h1

theorem eq_of_associated_of_isRegularParameterSystem {R : Type*} [CommRing R] [IsRegularLocalRing R] {n : ℕ} (r : Fin n → R)
    (h : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem R n r) {k l : Fin n} (hkl : Associated (r k) (r l)) : k = l := by
  by_contra hne
  obtain ⟨u, hu⟩ := hkl
  have hI := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.OpennessOfStrictNormalCrossingsLocus.linearIndependentCotangent_of_isRegularParameterSystem r h
  have hsum : ∑ i, (Pi.single k (u : R) - Pi.single l 1 : Fin n → R) i * r i = 0 := by
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single k, Finset.sum_eq_single l]
    · simp [← hu, mul_comm]
    · intro b _ hb; simp [hb]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  have h1 := hI.2 _ (by rw [hsum]; exact Ideal.zero_mem _) l
  have hne' : l ≠ k := fun e => hne e.symm
  simp [hne'] at h1

theorem prime_dvd_prod_pow_iff {O : Type*} [CommRing O] [IsDomain O] {n : ℕ} (z : Fin n → O) (hz : ∀ k, Prime (z k))
    (hinj : ∀ k l, Associated (z k) (z l) → k = l) (b : Fin n → ℕ) (k : Fin n) :
    z k ∣ ∏ i, z i ^ b i ↔ b k ≠ 0 := by
  constructor
  · intro hd
    obtain ⟨i, -, hi⟩ := ((hz k).dvd_finsetProd_iff _).mp hd
    by_cases hb : b i = 0
    · rw [hb, pow_zero] at hi
      exact absurd (isUnit_of_dvd_one hi) (hz k).not_isUnit
    · have := hinj k i ((hz k).associated_of_dvd (hz i) ((hz k).dvd_of_dvd_pow hi))
      rwa [this]
  · intro hb
    exact (dvd_pow_self (z k) hb).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ k))

theorem prod_pow_mem_prime_iff {O : Type*} [CommRing O] {n : ℕ} (z : Fin n → O) (b : Fin n → ℕ) (q : Ideal O) [hq : q.IsPrime] :
    ∏ i, z i ^ b i ∈ q ↔ ∃ i, b i ≠ 0 ∧ z i ∈ q := by
  rw [hq.prod_mem_iff]
  constructor
  · rintro ⟨i, -, hi⟩
    by_cases hb : b i = 0
    · rw [hb, pow_zero] at hi
      exact absurd ((Ideal.eq_top_iff_one q).mpr hi) hq.ne_top
    · exact ⟨i, hb, hq.mem_of_pow_mem _ hi⟩
  · rintro ⟨i, hb, hi⟩
    exact ⟨i, Finset.mem_univ _, Ideal.pow_mem_of_mem _ hi _ (Nat.pos_of_ne_zero hb)⟩

theorem exists_span_eq_span_prod_pow_of_forall_prime {O : Type u} [CommRing O] [IsDomain O] [UniqueFactorizationMonoid O] {n : ℕ} (z : Fin n → O)
    (hz : ∀ k, Prime (z k)) (S : Finset (Fin n)) (x : O)
    (hx : ∀ q : Ideal O, q.IsPrime → x ∈ q → ∏ i ∈ S, z i ∈ q) :
    ∃ b : Fin n → ℕ, Ideal.span {x} = Ideal.span {∏ k, z k ^ b k} := by
  have hx0 : x ≠ 0 := by
    intro h0
    have := hx ⊥ Ideal.isPrime_bot (h0 ▸ Ideal.zero_mem _)
    rw [Ideal.mem_bot, Finset.prod_eq_zero_iff] at this
    obtain ⟨i, -, hi⟩ := this
    exact (hz i).ne_zero hi
  have hpr : ∀ p : O, Prime p → p ∣ x → ∃ k, Associated p (z k) := by
    intro p hp hpx
    have hI : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
    have h1 := hx _ hI (Ideal.mem_span_singleton.mpr hpx)
    rw [Ideal.mem_span_singleton] at h1
    obtain ⟨i, -, hi⟩ := (hp.dvd_finsetProd_iff _).mp h1
    exact ⟨i, hp.associated_of_dvd (hz i) hi⟩
  suffices key : ∀ y : O, y ≠ 0 → (∀ p : O, Prime p → p ∣ y → ∃ k, Associated p (z k)) →
      ∃ b : Fin n → ℕ, Associated y (∏ k, z k ^ b k) by
    obtain ⟨b, hb⟩ := key x hx0 hpr
    exact ⟨b, Ideal.span_singleton_eq_span_singleton.mpr hb⟩
  intro y
  induction y using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact fun h => absurd rfl h
  | h₂ y hu =>
    intro _ _
    exact ⟨0, by simpa using associated_one_iff_isUnit.mpr hu⟩
  | h₃ y p hy0 hp ih =>
    intro hpy hprime
    obtain ⟨k, hk⟩ := hprime p hp (dvd_mul_right p y)
    obtain ⟨b, hb⟩ := ih hy0 (fun q hq hqy => hprime q hq (dvd_mul_of_dvd_right hqy p))
    refine ⟨b + Pi.single k 1, ?_⟩
    have e : ∏ i, z i ^ (b + Pi.single k 1 : Fin n → ℕ) i = z k * ∏ i, z i ^ b i := by
      simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
      rw [mul_comm]
      congr 1
      rw [Finset.prod_eq_single k]
      · simp
      · intro i _ hi; simp [hi]
      · simp
    rw [e]
    exact hk.mul_mul hb

theorem span_map_prod_pow_eq_of_isUnit {O O' : Type*} [CommRing O] [CommRing O'] (φ : O →+* O') {n : ℕ} (z : Fin n → O) (k : Fin n)
    (hu : ∀ i, i ≠ k → IsUnit (φ (z i))) (a : Fin n → ℕ) :
    Ideal.span {φ (∏ i, z i ^ a i)} = Ideal.span {φ (z k) ^ a k} := by
  rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), map_pow]
  refine Ideal.span_singleton_mul_right_unit ?_ _
  refine IsUnit.prod_iff.mpr ?_
  intro i hi
  rw [map_pow]
  exact (hu i (Finset.ne_of_mem_erase hi)).pow _

theorem eq_one_and_eq_of_isSncIdealFamily_top {O : Type u} [CommRing O] [IsLocalRing O] {ι : Type} (H : ι → Ideal O) (hS : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.IsSncIdealFamily O ⊤ H)
    (π : O) (hπ : π ∈ maximalIdeal O) (j j' : ι) (a a' : ℕ) (ha : a ≠ 0) (ha' : a' ≠ 0)
    (hj : H j = Ideal.span {π ^ a}) (hj' : H j' = Ideal.span {π ^ a'}) : a = 1 ∧ j = j' := by
  obtain ⟨hreg, n, z, b, aa, hrs, hP, hH, c1, c2, c3⟩ := hS
  obtain ⟨hdom, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FiberSaturatedLogResolution.UniqueFactorizationRegularLocal.isDomain_and_uniqueFactorizationMonoid_of_isRegularLocalRing O
  have hzm : ∀ k, z k ∈ maximalIdeal O := fun k => hrs.1 ▸ Ideal.subset_span ⟨k, rfl⟩
  have hb : ∀ k, b k = 0 := by
    intro k
    by_contra hk
    have hm : ∏ i, z i ^ b i ∈ maximalIdeal O := (prod_pow_mem_prime_iff z b _).mpr ⟨k, hk, hzm k⟩
    have : (⊤ : Ideal O) ≤ maximalIdeal O := hP ▸ (Ideal.span_singleton_le_iff_mem _).mpr hm
    exact (maximalIdeal.isMaximal O).ne_top (top_le_iff.mp this)
  have hπu : ¬ IsUnit π := mem_nonunits_iff.mp ((mem_maximalIdeal π).mp hπ)
  have key : ∀ (j : ι) (a : ℕ), a ≠ 0 → H j = Ideal.span {π ^ a} →
      a = 1 ∧ ∃ l, aa j l ≠ 0 ∧ Associated π (z l) := by
    intro j a ha hj
    have hne : ∃ l, aa j l ≠ 0 := by
      by_contra hno
      push_neg at hno
      have h1 : H j = ⊤ := by rw [hH j]; simp [hno]
      rw [hj, Ideal.span_singleton_eq_top] at h1
      exact hπu ((isUnit_pow_iff ha).mp h1)
    obtain ⟨l, hl⟩ := hne
    have hl1 : aa j l = 1 := by have := c1 j l (hb l); omega
    have hprod : ∏ k, z k ^ aa j k = z l := by
      rw [Finset.prod_eq_single l]
      · rw [hl1, pow_one]
      · intro k _ hk
        have : aa j k = 0 := by
          by_contra hk0
          exact hk (c2 j k l (hb k) (hb l) hk0 hl)
        rw [this, pow_zero]
      · simp
    have hass : Associated (π ^ a) (z l) := by
      rw [← Ideal.span_singleton_eq_span_singleton, ← hj, hH j, hprod]
    have hpr : Prime (π ^ a) := hass.symm.prime (prime_of_isRegularParameterSystem z hrs l)
    have ha1 : a = 1 := by
      by_contra ha1
      have e : π ^ a = π * π ^ (a - 1) := by rw [← pow_succ']; congr 1; omega
      rcases hpr.irreducible.isUnit_or_isUnit e with h | h
      · exact hπu h
      · exact hπu ((isUnit_pow_iff (by omega)).mp h)
    subst ha1
    exact ⟨rfl, l, hl, by simpa using hass⟩
  obtain ⟨rfl, l, hl, hπl⟩ := key j a ha hj
  obtain ⟨-, l', hl', hπl'⟩ := key j' a' ha' hj'
  have hll : l = l' := eq_of_associated_of_isRegularParameterSystem z hrs (hπl.symm.trans hπl')
  subst hll
  exact ⟨rfl, c3 j j' l (hb l) hl hl'⟩

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.SimpleNormalCrossingsComparison
