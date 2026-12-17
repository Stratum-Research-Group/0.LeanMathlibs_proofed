import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IntegralEquations
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.ValuativeIntegralClosureSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.IntegralityOverIdeals
section

section
variable {A : Type*} [CommRing A]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.shiftedIdeal (Q m : Ideal A) (k : A) (i : ℕ) : Ideal A where
  carrier := {c | ∃ y ∈ m, c - k ^ i * y ∈ Q}
  add_mem' := by
    rintro a b ⟨y, hy, ha⟩ ⟨y', hy', hb⟩
    refine ⟨y + y', m.add_mem hy hy', ?_⟩
    have : a + b - k ^ i * (y + y') = (a - k ^ i * y) + (b - k ^ i * y') := by ring
    rw [this]; exact Q.add_mem ha hb
  zero_mem' := ⟨0, m.zero_mem, by simp⟩
  smul_mem' := by
    rintro c a ⟨y, hy, ha⟩
    refine ⟨c * y, m.mul_mem_left c hy, ?_⟩
    have : c • a - k ^ i * (c * y) = c * (a - k ^ i * y) := by rw [smul_eq_mul]; ring
    rw [this]; exact Q.mul_mem_left c ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.pow_le_shiftedIdeal {Q m X : Ideal A} {k : A} (hX : X ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.shiftedIdeal Q m k 1) : ∀ i, 1 ≤ i → X ^ i ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.shiftedIdeal Q m k i := by
  intro i hi
  induction i with
  | zero => omega
  | succ i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hi'
    · simpa using hX
    rw [pow_succ', Ideal.mul_le]
    intro r hr s hs
    obtain ⟨y, hy, hr'⟩ := hX hr
    obtain ⟨y', hy', hs'⟩ := ih hi' hs
    refine ⟨y * y', m.mul_mem_right _ hy, ?_⟩
    have e : r * s - k ^ (i + 1) * (y * y') = (r - k ^ 1 * y) * s + k * y * (s - k ^ i * y') := by ring
    rw [e]
    exact Q.add_mem (Q.mul_mem_right _ hr') (Q.mul_mem_left _ hs')

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.not_isIntegralOverIdeal_of_le_shiftedIdeal {Q m X : Ideal A} [hQ : Q.IsPrime] (hm : m ≠ ⊤) (hQm : Q ≤ m) {k : A} (hk : k ∉ Q)
    (hX : X ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.shiftedIdeal Q m k 1) : ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IsIntegralOverIdeal X k := by
  rintro ⟨n, c, hn, hc, heq⟩
  have hS : ∀ i, 1 ≤ i → c i ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.shiftedIdeal Q m k i := fun i hi => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.pow_le_shiftedIdeal hX i hi (hc i)
  choose! y hy hyQ using hS
  have key : k ^ n * (1 + ∑ i ∈ Finset.range n, y (n - i)) ∈ Q := by
    have e : k ^ n * (1 + ∑ i ∈ Finset.range n, y (n - i)) =
        (k ^ n + ∑ i ∈ Finset.range n, c (n - i) * k ^ i) -
          ∑ i ∈ Finset.range n, (c (n - i) - k ^ (n - i) * y (n - i)) * k ^ i := by
      rw [mul_add, mul_one, Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : n - i + i = n := by have := Finset.mem_range.1 hi; omega
      have hp : k ^ n = k ^ (n - i) * k ^ i := by rw [← pow_add, hi']
      rw [hp]; ring
    rw [e, heq, zero_sub]
    refine Q.neg_mem_iff.2 (Q.sum_mem fun i hi => Q.mul_mem_right _ (hyQ _ ?_))
    have := Finset.mem_range.1 hi; omega
  rcases hQ.mem_or_mem key with h | h
  · exact hk (hQ.mem_of_pow_mem n h)
  · refine hm ((Ideal.eq_top_iff_one m).2 ?_)
    have h1 : (1 : A) = (1 + ∑ i ∈ Finset.range n, y (n - i)) - ∑ i ∈ Finset.range n, y (n - i) := by ring
    rw [h1]
    refine m.sub_mem (hQm h) (m.sum_mem fun i hi => hy _ ?_)
    have := Finset.mem_range.1 hi; omega

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.not_isIntegralOverIdeal_sup_span_mul {P 𝔭 G : Ideal A} [P.IsPrime] (h𝔭 : 𝔭 ≠ ⊤) (hP : P ≤ 𝔭) (hG : G ≤ P) {k : A}
    (hk : k ∉ P) : ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IsIntegralOverIdeal (G ⊔ Ideal.span {k} * 𝔭) k := by
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.not_isIntegralOverIdeal_of_le_shiftedIdeal h𝔭 hP hk (sup_le (fun g hg => ⟨0, 𝔭.zero_mem, by simpa using hG hg⟩) ?_)
  rw [Ideal.mul_le]
  intro r hr s hs
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hr
  exact ⟨a * s, 𝔭.mul_mem_left a hs, by simp [show a * k * s - k * (a * s) = 0 by ring]⟩

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.mem_of_isIntegralOverIdeal_of_valuationRing {R : Type*} [CommRing R] [IsDomain R] [ValuationRing R] {J : Ideal R} {y : R}
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IsIntegralOverIdeal J y) : y ∈ J := by
  by_contra hy
  have hy0 : y ≠ 0 := fun h0 => hy (h0 ▸ J.zero_mem)
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.not_isIntegralOverIdeal_of_le_shiftedIdeal (Q := ⊥) (IsLocalRing.maximalIdeal.isMaximal R).ne_top bot_le
    (by simpa using hy0) (fun a ha => ?_) h
  rcases ValuationRing.dvd_total a y with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact absurd (ht ▸ J.mul_mem_right t ha) hy
  · refine ⟨t, ?_, by simp [ht]⟩
    intro ht'
    exact hy (by
      obtain ⟨u, hu⟩ := ht'
      have e : y = a * ↑u⁻¹ := by rw [ht, ← hu, mul_assoc, Units.mul_inv, mul_one]
      rw [e]; exact J.mul_mem_right _ ha)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.isIntegralOverIdeal_map {A R : Type*} [CommRing A] [CommRing R] (ψ : A →+* R) {I : Ideal A} {f : A}
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IsIntegralOverIdeal I f) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IsIntegralOverIdeal (I.map ψ) (ψ f) := by
  obtain ⟨n, c, hn, hc, heq⟩ := h
  refine ⟨n, fun i => ψ (c i), hn, fun i => ?_, ?_⟩
  · rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem ψ (hc i)
  · have e := congrArg ψ heq
    simpa [map_add, map_sum, map_mul, map_pow] using e

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.IntegralityOverIdeals
