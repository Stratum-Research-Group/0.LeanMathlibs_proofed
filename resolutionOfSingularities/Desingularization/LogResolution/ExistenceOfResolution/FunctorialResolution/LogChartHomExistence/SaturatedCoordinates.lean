import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.Flatness
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePrimeIdeal.SpanPrimality
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.ExponentsOfMonomialDifference
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.SpanMembershipOfMonomialEquation
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.SaturatedCoordinates
section

open MvPolynomial

universe u

section

variable {R : Type*} [CommRing R]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.IsSaturatedAt (q : Ideal R) (π : R) : Prop :=
  ∀ μ a b : R, μ ∉ q → π ∣ μ * a * b → ∃ μ', μ' ∉ q ∧ (π ∣ μ' * a ∨ π ∣ μ' * b)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.prod_pow_update_eq {M : Type*} [CommMonoid M] {n : ℕ} (π : Fin n → M) (m : Fin n → ℕ) (l : Fin n) (e : ℕ) :
    ∏ k, π k ^ (Function.update m l e k) = π l ^ e * ∏ k ∈ Finset.univ.erase l, π k ^ m k := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl (fun k hk => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.prod_pow_eq_mul_prod_erase {M : Type*} [CommMonoid M] {n : ℕ} (π : Fin n → M) (m : Fin n → ℕ) (l : Fin n) :
    ∏ k, π k ^ m k = π l ^ m l * ∏ k ∈ Finset.univ.erase l, π k ^ m k := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.prod_not_mem_of_prime {q : Ideal R} [q.IsPrime] {ι : Type*} (s : Finset ι) (f : ι → R) (h : ∀ i ∈ s, f i ∉ q) :
    ∏ i ∈ s, f i ∉ q := by
  intro hm
  obtain ⟨i, hi, hfi⟩ := Ideal.IsPrime.prod_mem_iff.1 hm
  exact h i hi hfi

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.exists_monomial_factor [IsDomain R] (q : Ideal R) [q.IsPrime] {n : ℕ} (π : Fin n → R) :
    ∀ (N : ℕ) (m : Fin n → ℕ), ∑ k, m k = N → (∀ k, m k ≠ 0 → π k ≠ 0 ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.IsSaturatedAt q (π k)) →
    ∀ (y z μ : R), μ ∉ q → y * z = μ * ∏ k, π k ^ m k →
    ∃ (a : Fin n → ℕ) (s t : R), (∀ k, a k ≤ m k) ∧ s ∉ q ∧ t ∉ q ∧ s * y = t * ∏ k, π k ^ a k := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro m hN hπ y z μ hμ hyz
  have h1q : (1 : R) ∉ q := fun h1 => (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).2 h1)
  by_cases h0 : ∀ k, m k = 0
  · have hp : ∏ k, π k ^ m k = 1 := Finset.prod_eq_one (fun k _ => by rw [h0 k, pow_zero])
    rw [hp, mul_one] at hyz
    refine ⟨0, 1, y, fun k => by simp, h1q, ?_, ?_⟩
    · intro hy; exact hμ (hyz ▸ q.mul_mem_right z hy)
    · simp
  push Not at h0
  obtain ⟨k, hk⟩ := h0
  obtain ⟨hπ0, hsat⟩ := hπ k hk
  set m' := Function.update m k (m k - 1) with hm'
  have hsplit : ∏ j, π j ^ m j = π k * ∏ j, π j ^ m' j := by
    rw [hm', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.prod_pow_update_eq, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.prod_pow_eq_mul_prod_erase π m k, ← mul_assoc, ← pow_succ',
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hk)]
  have hle : ∀ j, m' j ≤ m j := by
    intro j
    by_cases hj : j = k
    · subst hj; rw [hm', Function.update_self]; exact Nat.sub_le _ _
    · rw [hm', Function.update_of_ne hj]
  have hlt : ∑ j, m' j < N := by
    rw [← hN]
    apply Finset.sum_lt_sum
    · intro j _; exact hle j
    · exact ⟨k, Finset.mem_univ _, by rw [hm', Function.update_self]; omega⟩
  have hπ' : ∀ j, m' j ≠ 0 → π j ≠ 0 ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.IsSaturatedAt q (π j) := by
    intro j hj
    apply hπ j
    by_cases hjk : j = k
    · subst hjk; exact hk
    · rwa [hm', Function.update_of_ne hjk] at hj
  have hdvd : π k ∣ 1 * y * z := ⟨μ * ∏ j, π j ^ m' j, by rw [one_mul, hyz, hsplit]; ring⟩
  have hμμ : ∀ μ' : R, μ' ∉ q → μ' * μ ∉ q :=
    fun μ' hμ' hm => (Ideal.IsPrime.mem_or_mem ‹_› hm).elim hμ' hμ
  obtain ⟨μ', hμ', hd | hd⟩ := hsat 1 y z h1q hdvd
  · obtain ⟨y', hy'⟩ := hd
    have e : π k * (y' * z) = π k * ((μ' * μ) * ∏ j, π j ^ m' j) := by
      rw [← mul_assoc, ← hy', mul_assoc, hyz, hsplit]; ring
    have e2 := mul_left_cancel₀ hπ0 e
    obtain ⟨a, s, t, ha, hs, ht, hst⟩ := ih _ hlt m' rfl hπ' y' z (μ' * μ) (hμμ μ' hμ') e2
    refine ⟨Function.update a k (a k + 1), s * μ', t, ?_,
      fun hm => (Ideal.IsPrime.mem_or_mem ‹_› hm).elim hs hμ', ht, ?_⟩
    · intro j
      by_cases hjk : j = k
      · subst hjk
        have := ha j
        rw [hm', Function.update_self] at this
        rw [Function.update_self]; omega
      · rw [Function.update_of_ne hjk]
        have := ha j
        rwa [hm', Function.update_of_ne hjk] at this
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.prod_pow_update_eq]
      calc s * μ' * y = s * (μ' * y) := by ring
        _ = s * (π k * y') := by rw [hy']
        _ = π k * (s * y') := by ring
        _ = π k * (t * ∏ j, π j ^ a j) := by rw [hst]
        _ = _ := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.prod_pow_eq_mul_prod_erase π a k]; ring
  · obtain ⟨z', hz'⟩ := hd
    have e : π k * (y * z') = π k * ((μ' * μ) * ∏ j, π j ^ m' j) := by
      calc π k * (y * z') = y * (π k * z') := by ring
        _ = y * (μ' * z) := by rw [hz']
        _ = μ' * (y * z) := by ring
        _ = _ := by rw [hyz, hsplit]; ring
    have e2 := mul_left_cancel₀ hπ0 e
    obtain ⟨a, s, t, ha, hs, ht, hst⟩ := ih _ hlt m' rfl hπ' y z' (μ' * μ) (hμμ μ' hμ') e2
    exact ⟨a, s, t, fun j => (ha j).trans (hle j), hs, ht, hst⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.exponent_eq_of_unit_mul_monomial_eq [IsDomain R] (q : Ideal R) {n : ℕ} (π : Fin n → R) (m β : Fin n → ℕ) (U V : R) (hU : U ∉ q)
    (hV : V ∉ q) (h : U * ∏ k, π k ^ m k = V * ∏ k, π k ^ β k) (l : Fin n) (hl0 : π l ≠ 0)
    (hnd : ∀ e : Fin n → ℕ, e l = 0 → ∀ μ, μ ∉ q → ¬ π l ∣ μ * ∏ k, π k ^ e k) : m l = β l := by
  have key : ∀ (m β : Fin n → ℕ) (U V : R), U ∉ q →
      U * ∏ k, π k ^ m k = V * ∏ k, π k ^ β k → ¬ m l < β l := by
    intro m β U V hU h hlt
    have e1 : U * ∏ k, π k ^ m k = π l ^ m l * (U * ∏ k, π k ^ (Function.update m l 0 k)) := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.prod_pow_update_eq, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.prod_pow_eq_mul_prod_erase π m l, pow_zero, one_mul]; ring
    have e2 : V * ∏ k, π k ^ β k = π l ^ m l *
        (π l * (V * π l ^ (β l - m l - 1) * ∏ k ∈ Finset.univ.erase l, π k ^ β k)) := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.prod_pow_eq_mul_prod_erase π β l]
      have : β l = m l + 1 + (β l - m l - 1) := by omega
      conv_lhs => rw [this]
      ring
    rw [e1, e2] at h
    have h3 := mul_left_cancel₀ (pow_ne_zero _ hl0) h
    exact hnd _ (Function.update_self _ _ _) U hU ⟨_, h3⟩
  rcases lt_trichotomy (m l) (β l) with hlt | heq | hgt
  · exact absurd hlt (key m β U V hU h)
  · exact heq
  · exact absurd hgt (key β m V U hV h.symm)

end

section

variable {n : ℕ} {S : Type u} [CommRing S] (p : ℕ) [Fact p.Prime] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.coordinate_dvd_iff {i : Fin n} (hα : C.α i ≠ 0) (s : S) :
    Ideal.Quotient.mk (Ideal.span {C.equation p}) (C.coord i) ∣ Ideal.Quotient.mk (Ideal.span {C.equation p}) s ↔
      s ∈ Ideal.span {(p : S), C.coord i} := by
  obtain ⟨w, hw⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePrimeIdeal.exists_p_eq_chartEquation_add_coord_mul p C hα
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [← map_mul, Ideal.Quotient.eq] at hc
    have h2 : s = (s - C.coord i * h) + C.coord i * h := by ring
    rw [h2]
    refine add_mem ?_ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    exact (Ideal.span_singleton_le_iff_mem _).2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePrimeIdeal.chartEquation_mem_span_p_coord p C hα) hc
  · intro hs
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 hs
    refine ⟨Ideal.Quotient.mk _ (a * w + b), ?_⟩
    rw [← map_mul, Ideal.Quotient.eq, ← hab, hw]
    have : a * (C.equation p + C.coord i * w) + b * C.coord i - C.coord i * (a * w + b) = a * C.equation p := by ring
    rw [this]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.prime_mem_of_coordinate_mem (q : Ideal (S ⧸ Ideal.span {C.equation p})) {k : Fin n} (hα : C.α k ≠ 0)
    (hk : Ideal.Quotient.mk _ (C.coord k) ∈ q) : Ideal.Quotient.mk (Ideal.span {C.equation p}) (p : S) ∈ q := by
  obtain ⟨w, hw⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePrimeIdeal.exists_p_eq_chartEquation_add_coord_mul p C hα
  have h0 : Ideal.Quotient.mk (Ideal.span {C.equation p}) (C.equation p) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton _))
  rw [hw, map_add, h0, zero_add, map_mul]
  exact q.mul_mem_right _ hk

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.isSaturatedAt_coordinate (q : Ideal (S ⧸ Ideal.span {C.equation p})) [q.IsPrime] {k : Fin n} (hα : C.α k ≠ 0)
    (hk : Ideal.Quotient.mk _ (C.coord k) ∈ q) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.IsSaturatedAt q (Ideal.Quotient.mk (Ideal.span {C.equation p}) (C.coord k)) := by
  have hpQ : (p : S) ∈ q.comap (Ideal.Quotient.mk (Ideal.span {C.equation p})) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.prime_mem_of_coordinate_mem p C q hα hk
  intro μ a b hμ hd
  obtain ⟨μ0, rfl⟩ := Ideal.Quotient.mk_surjective μ
  obtain ⟨a0, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b0, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, ← map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.coordinate_dvd_iff p C hα] at hd
  rcases _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePrimeIdeal.exists_mul_mem_span_of_mul_mul_mem p C (q.comap (Ideal.Quotient.mk (Ideal.span {C.equation p}))) k hpQ hk
      (show μ0 ∉ q.comap (Ideal.Quotient.mk (Ideal.span {C.equation p})) from hμ) hd with
    ⟨μ', hμ', h1⟩ | ⟨μ', hμ', h1⟩
  · exact ⟨Ideal.Quotient.mk _ μ', hμ', Or.inl (by rw [← map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.coordinate_dvd_iff p C hα]; exact h1)⟩
  · exact ⟨Ideal.Quotient.mk _ μ', hμ', Or.inr (by rw [← map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.coordinate_dvd_iff p C hα]; exact h1)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.unit_mul_monomial_not_mem_span_pair (Q : Ideal S) [Q.IsPrime] (hpQ : (p : S) ∈ Q) {l : Fin n} (hlQ : C.coord l ∈ Q)
    (e : Fin n → ℕ) (he : e l = 0) (μ : S) (hμ : μ ∉ Q) :
    μ * ∏ k, C.coord k ^ e k ∉ Ideal.span {(p : S), C.coord l} := by
  intro hm
  obtain ⟨b1, b2, hb⟩ := Ideal.mem_span_pair.1 hm
  have hfl := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.flat_of_formallyEtale_of_essFiniteType C.τ C.etale C.eft
  let _ : Algebra (MvPolynomial (Fin n) ℤ) S := C.τ.toAlgebra
  have : Module.Flat (MvPolynomial (Fin n) ℤ) S := hfl
  have ham : ∀ x, algebraMap (MvPolynomial (Fin n) ℤ) S x = C.τ x := fun x => rfl
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.coord] at hb hlQ
  have e' : algebraMap (MvPolynomial (Fin n) ℤ) S (∏ j, X j ^ e j) * μ =
      algebraMap (MvPolynomial (Fin n) ℤ) S (MvPolynomial.C (p : ℤ)) * b1 +
        algebraMap (MvPolynomial (Fin n) ℤ) S (X l) * b2 := by
    rw [ham, ham, ham, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.map_C_natCast, map_prod]
    simp only [map_pow]
    linear_combination -hb
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.mem_span_pair_of_algebraMap_mul_eq (∏ j, X j ^ e j) (MvPolynomial.C (p : ℤ)) (X l)
      (fun a c1 c2 hab => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.mem_span_C_X_of_prod_X_pow_mul_eq p l e he a c1 c2 hab) e'
  apply hμ
  refine (Ideal.span_le.2 ?_) h1
  intro x hx
  rcases hx with rfl | hx
  · rw [ham, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.map_C_natCast]; exact hpQ
  · rw [Set.mem_singleton_iff] at hx; rw [hx]; exact hlQ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.coordinate_not_dvd_unit_mul_monomial (q : Ideal (S ⧸ Ideal.span {C.equation p})) [q.IsPrime] {l : Fin n} (hα : C.α l ≠ 0)
    (hl : Ideal.Quotient.mk _ (C.coord l) ∈ q) (e : Fin n → ℕ) (he : e l = 0) (μ : S ⧸ Ideal.span {C.equation p})
    (hμ : μ ∉ q) :
    ¬ Ideal.Quotient.mk _ (C.coord l) ∣ μ * ∏ k, Ideal.Quotient.mk (Ideal.span {C.equation p}) (C.coord k) ^ e k := by
  obtain ⟨μ0, rfl⟩ := Ideal.Quotient.mk_surjective μ
  intro hd
  simp_rw [← map_pow] at hd
  rw [← map_prod, ← map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.coordinate_dvd_iff p C hα] at hd
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.unit_mul_monomial_not_mem_span_pair p C (q.comap (Ideal.Quotient.mk (Ideal.span {C.equation p})))
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.prime_mem_of_coordinate_mem p C q hα hl) hl e he μ0 hμ hd

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.coordinate_ne_zero_quotient [Nontrivial (S ⧸ Ideal.span {C.equation p})] {l : Fin n} (hα : C.α l ≠ 0) :
    Ideal.Quotient.mk (Ideal.span {C.equation p}) (C.coord l) ≠ 0 :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.coord_ne_zero p (Fact.out : p.Prime).ne_zero C.τ
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.flat_of_formallyEtale_of_essFiniteType C.τ C.etale C.eft)
    (Ideal.Quotient.mk _) (C.equation p) C.g C.α rfl Ideal.mk_ker l hα

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.SaturatedCoordinates
