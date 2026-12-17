import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.FormallyEtaleLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.SaturatedCoordinates
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.ExponentsOfMonomialDifference
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.EtaleBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.MonomialFactorization
section

open MvPolynomial

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.exists_monomial_factorization {n n' : ℕ} {S S' : Type u} [CommRing S] [CommRing S'] (p : ℕ) [Fact p.Prime] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S)
    (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') [IsDomain (S' ⧸ Ideal.span {C'.equation p})]
    (φ : (S ⧸ Ideal.span {C.equation p}) →+* (S' ⧸ Ideal.span {C'.equation p}))
    (hspan : Ideal.span {φ (Ideal.Quotient.mk _ (∏ i, C.coord i ^ C.α i))} =
      Ideal.span {Ideal.Quotient.mk (Ideal.span {C'.equation p}) (∏ l, C'.coord l ^ C'.α l)})
    (q : Ideal (S' ⧸ Ideal.span {C'.equation p})) [q.IsPrime] :
    ∃ (a : Fin n → Fin n' → ℕ) (s t : Fin n → S' ⧸ Ideal.span {C'.equation p}),
      (∀ i l, a i l ≠ 0 → C'.α l ≠ 0 ∧ Ideal.Quotient.mk _ (C'.coord l) ∈ q) ∧ (∀ i, s i ∉ q) ∧ (∀ i, t i ∉ q) ∧
      (∀ i ∈ C.xs, s i * φ (Ideal.Quotient.mk _ (C.coord i)) =
        t i * ∏ l, Ideal.Quotient.mk (Ideal.span {C'.equation p}) (C'.coord l) ^ a i l) ∧
      (∀ i ∉ C.xs, a i = 0) ∧
      ∀ l, Ideal.Quotient.mk (Ideal.span {C'.equation p}) (C'.coord l) ∈ q → ∑ i ∈ C.xs, C.α i * a i l = C'.α l := by
  classical
  set π : Fin n' → S' ⧸ Ideal.span {C'.equation p} := fun l => Ideal.Quotient.mk _ (C'.coord l) with hπdef
  set y : Fin n → S' ⧸ Ideal.span {C'.equation p} := fun i => φ (Ideal.Quotient.mk _ (C.coord i)) with hydef
  have hX : Ideal.Quotient.mk (Ideal.span {C'.equation p}) (∏ l, C'.coord l ^ C'.α l) = ∏ l, π l ^ C'.α l := by
    simp only [map_prod, map_pow, hπdef]
  have hY : φ (Ideal.Quotient.mk _ (∏ i, C.coord i ^ C.α i)) = ∏ i, y i ^ C.α i := by
    simp only [map_prod, map_pow, hydef]
  rw [hX, hY] at hspan
  have h2 : ∏ l, π l ^ C'.α l ∈ Ideal.span {∏ i, y i ^ C.α i} := by rw [hspan]; exact Ideal.subset_span rfl
  have h1 : ∏ i, y i ^ C.α i ∈ Ideal.span {∏ l, π l ^ C'.α l} := by rw [← hspan]; exact Ideal.subset_span rfl
  obtain ⟨r2, hr2⟩ := Ideal.mem_span_singleton'.1 h2
  obtain ⟨r1, hr1⟩ := Ideal.mem_span_singleton'.1 h1
  have hπ0 : ∀ l, C'.α l ≠ 0 → π l ≠ 0 := fun l hl => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.coordinate_ne_zero_quotient p C' hl
  have hX0 : ∏ l, π l ^ C'.α l ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro l _
    by_cases hl : C'.α l = 0
    · rw [hl, pow_zero]; exact one_ne_zero
    · exact pow_ne_zero _ (hπ0 l hl)
  have hr12 : r1 * r2 = 1 := by
    have e : (r1 * r2 - 1) * ∏ l, π l ^ C'.α l = 0 := by
      have : r1 * r2 * ∏ l, π l ^ C'.α l = ∏ l, π l ^ C'.α l := by rw [mul_comm r1 r2, mul_assoc, hr1, hr2]
      rw [sub_mul, this, one_mul, sub_self]
    exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_right hX0)
  have hr1q : r1 ∉ q := fun h => (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).2 (hr12 ▸ q.mul_mem_right r2 h))
  set m : Fin n' → ℕ := fun l => if π l ∈ q then C'.α l else 0 with hmdef
  set μ : S' ⧸ Ideal.span {C'.equation p} := ∏ l, if π l ∈ q then 1 else π l ^ C'.α l with hμdef
  have hXμ : ∏ l, π l ^ C'.α l = μ * ∏ l, π l ^ m l := by
    rw [hμdef, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun l _ => ?_)
    simp only [hmdef]; split_ifs <;> simp
  have hμq : μ ∉ q := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.prod_not_mem_of_prime _ _ (fun l _ => ?_)
    split_ifs with h
    · exact fun h1 => (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).2 h1)
    · exact fun h1 => h (Ideal.IsPrime.mem_of_pow_mem ‹_› _ h1)
  have hmπ : ∀ l, m l ≠ 0 → π l ≠ 0 ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.IsSaturatedAt q (π l) := by
    intro l hl
    simp only [hmdef] at hl
    split_ifs at hl with h
    · exact ⟨hπ0 l hl, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.isSaturatedAt_coordinate p C' q hl h⟩
    · exact absurd rfl hl
  have H : ∀ i, ∃ (a : Fin n' → ℕ) (s t : S' ⧸ Ideal.span {C'.equation p}), (∀ l, a l ≤ m l) ∧ s ∉ q ∧ t ∉ q ∧
      (i ∈ C.xs → s * y i = t * ∏ l, π l ^ a l) ∧ (i ∉ C.xs → a = 0) := by
    intro i
    by_cases hi : i ∈ C.xs
    · have hα : C.α i ≠ 0 := Nat.one_le_iff_ne_zero.1 (C.α_pos i hi)
      obtain ⟨z, hz⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.dvd_prod_pow y C.α i hα
      obtain ⟨a, s, t, ha, hs, ht, hst⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.exists_monomial_factor q π _ m rfl hmπ (y i) (r2 * z) μ hμq (by
        rw [← hXμ, ← hr2, hz]; ring)
      exact ⟨a, s, t, ha, hs, ht, fun _ => hst, fun h => absurd hi h⟩
    · refine ⟨0, 1, 1, fun l => Nat.zero_le _, ?_, ?_, fun h => absurd h hi, fun _ => rfl⟩ <;>
        exact fun h1 => (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).2 h1)
  choose a s t ha hs ht hst hz using H
  have hsupp : ∀ i l, a i l ≠ 0 → C'.α l ≠ 0 ∧ π l ∈ q := by
    intro i l hil
    have := ha i l
    simp only [hmdef] at this
    split_ifs at this with h
    · exact ⟨by omega, h⟩
    · omega
  refine ⟨a, s, t, hsupp, hs, ht, fun i hi => hst i hi, hz, ?_⟩
  intro l hl
  by_cases hα : C'.α l = 0
  · rw [hα]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    by_cases h0 : a i l = 0
    · rw [h0, mul_zero]
    · exact absurd hα (hsupp i l h0).1
  have hmono := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.prod_pow_eq_monomial_mul_prod C.xs C.α C.α_zero a π t (fun i => s i * y i)
    (fun i hi => by rw [hst i hi, mul_comm])
  have hrel : ((∏ i, s i ^ C.α i) * r1) * ∏ l, π l ^ C'.α l =
      (∏ i ∈ C.xs, t i ^ C.α i) * ∏ l, π l ^ (∑ i ∈ C.xs, C.α i * a i l) := by
    have e1 : ∏ i, (s i * y i) ^ C.α i = (∏ i, s i ^ C.α i) * ∏ i, y i ^ C.α i := by
      simp_rw [mul_pow]; rw [Finset.prod_mul_distrib]
    rw [mul_assoc, hr1, ← e1, hmono, mul_comm]
  have hU : (∏ i, s i ^ C.α i) * r1 ∉ q := fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.prod_not_mem_of_prime _ _ (fun i _ h' => hs i (Ideal.IsPrime.mem_of_pow_mem ‹_› _ h'))) hr1q
  have hV : ∏ i ∈ C.xs, t i ^ C.α i ∉ q :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.prod_not_mem_of_prime _ _ (fun i _ h' => ht i (Ideal.IsPrime.mem_of_pow_mem ‹_› _ h'))
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.exponent_eq_of_unit_mul_monomial_eq q π _ _ _ _ hU hV hrel l (hπ0 l hα)
    (fun e he μ' hμ' => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.coordinate_not_dvd_unit_mul_monomial p C' q hα hl e he μ' hμ')).symm

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.MonomialFactorization
