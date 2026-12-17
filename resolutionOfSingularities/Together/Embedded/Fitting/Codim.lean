import Mathlib
import Together.Embedded.GoodPoints
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain

universe u

namespace Together.Embedded

open Desingularization

theorem span_rsop_isPrime_and_card_le_height {R : Type u} [CommRing R] [IsRegularLocalRing R] {n : ℕ}
    {g : Fin n → R} (hg : IsRegularSystemOfParameters R n g) (T : Finset (Fin n)) :
    (Ideal.span (g '' (T : Set (Fin n)))).IsPrime ∧
      (T.card : ℕ∞) ≤ (Ideal.span (g '' (T : Set (Fin n)))).height := by
  classical
  have hprime : ∀ T : Finset (Fin n), (Ideal.span (g '' (T : Set (Fin n)))).IsPrime := by
    intro T
    haveI := GoodPoints.isRegularLocalRing_quotient hg T
    have : IsDomain (R ⧸ Ideal.span (g '' (T : Set (Fin n)))) := inferInstance
    exact (Ideal.Quotient.isDomain_iff_prime _).mp this
  have hdim : ∀ T : Finset (Fin n),
      ringKrullDim (R ⧸ Ideal.span (g '' (T : Set (Fin n)))) + T.card = (n : WithBot ℕ∞) := by
    intro T
    haveI := GoodPoints.isRegularLocalRing_quotient hg T
    rw [hg.2]
    exact (GoodPoints.isRegularSystemOfParameters_quotient hg T).2
  refine ⟨hprime T, ?_⟩
  induction T using Finset.induction_on with
  | empty => simp
  | insert t T ht ih =>
    haveI := hprime T
    haveI := hprime (insert t T)
    have hlt : Ideal.span (g '' (T : Set (Fin n))) <
        Ideal.span (g '' ((insert t T : Finset (Fin n)) : Set (Fin n))) := by
      refine lt_of_le_of_ne (Ideal.span_mono (Set.image_mono (by simp))) ?_
      intro heq
      have h1 := hdim T
      have h2 := hdim (insert t T)
      rw [← heq, Finset.card_insert_of_notMem ht] at h2
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, h1] at h2
      have : ((n + 1 : ℕ) : WithBot ℕ∞) = (n : ℕ) := by exact_mod_cast h2
      exact absurd (by exact_mod_cast this : n + 1 = n) (by omega)
    have hh := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    rw [Finset.card_insert_of_notMem ht]
    calc ((T.card + 1 : ℕ) : ℕ∞) = (T.card : ℕ∞) + 1 := by push_cast; rfl
      _ ≤ (Ideal.span (g '' (T : Set (Fin n)))).height + 1 := by gcongr
      _ ≤ _ := hh

theorem unique_minimalPrime_of_isPrime_map {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (p : Ideal A) [p.IsPrime] [IsLocalization.AtPrime B p] (I : Ideal A)
    [hJ : (I.map (algebraMap A B)).IsPrime] :
    (I.map (algebraMap A B)).under A ∈ I.minimalPrimes ∧
      (I.map (algebraMap A B)).under A ≤ p ∧
      (∀ q ∈ I.minimalPrimes, q ≤ p → q = (I.map (algebraMap A B)).under A) ∧
      ((I.map (algebraMap A B)).under A).height = (I.map (algebraMap A B)).height := by
  have hJ' : (I.map (algebraMap A B)).minimalPrimes = {I.map (algebraMap A B)} :=
    Ideal.minimalPrimes_eq_subsingleton_self
  have hmap := IsLocalization.minimalPrimes_map p.primeCompl B I
  have h1 : (I.map (algebraMap A B)).under A ∈ I.minimalPrimes := by
    have : I.map (algebraMap A B) ∈ (I.map (algebraMap A B)).minimalPrimes := by
      rw [hJ']; rfl
    rw [hmap] at this
    exact this
  haveI : IsLocalRing B := IsLocalization.AtPrime.isLocalRing B p
  have h2 : (I.map (algebraMap A B)).under A ≤ p := by
    have hJm : I.map (algebraMap A B) ≤ IsLocalRing.maximalIdeal B :=
      IsLocalRing.le_maximalIdeal hJ.ne_top
    rw [← IsLocalization.AtPrime.under_maximalIdeal B p]
    exact Ideal.comap_mono hJm
  refine ⟨h1, h2, ?_, IsLocalization.height_under p.primeCompl _⟩
  intro q hq hqp
  have hqprime : q.IsPrime := hq.1.1
  have hdisj : Disjoint (p.primeCompl : Set A) q :=
    Set.disjoint_left.mpr fun x hx hxq => hx (hqp hxq)
  have hqu : (q.map (algebraMap A B)).under A = q :=
    IsLocalization.under_map_of_isPrime_disjoint p.primeCompl B hqprime hdisj
  have hmem : q.map (algebraMap A B) ∈ (I.map (algebraMap A B)).minimalPrimes := by
    rw [hmap]
    show (q.map (algebraMap A B)).under A ∈ I.minimalPrimes
    rw [hqu]
    exact hq
  rw [hJ'] at hmem
  rw [← hqu, Set.mem_singleton_iff.mp hmem]

end Together.Embedded
