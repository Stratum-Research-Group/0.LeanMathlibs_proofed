import Desingularization.SemistableReduction.ChartsOfValuations.ChartDescent
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts
open Desingularization.SemistableReduction.LocalMonomialization

namespace DescentOfAdjoinedRoot
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem pow_mul_hasseDeriv_eval_add_eq_sum (f : Polynomial Ω) (c' d : Ω) (i : ℕ) :
    d ^ i * (hasseDeriv i f).eval (d + c') =
      ∑ j ∈ Finset.range (f.natDegree + 1), ((j.choose i : ℕ) : Ω) * (hasseDeriv j f).eval c' * d ^ j := by
  rw [← taylor_coeff, ← taylor_taylor, taylor_coeff]
  have hP : (taylor c' f).natDegree < f.natDegree + 1 := by rw [natDegree_taylor]; omega
  conv_lhs => rw [(taylor c' f).as_sum_range' _ hP]
  rw [map_sum, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hasseDeriv_monomial, eval_monomial, taylor_coeff]
  rcases lt_or_ge j i with h | h
  · simp [Nat.choose_eq_zero_of_lt h]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, pow_add]; ring

theorem eval_eq_sum_hasseDeriv_eval_mul_sub_pow (f : Polynomial Ω) (τ c : Ω) :
    f.eval c = ∑ i ∈ Finset.range (f.natDegree + 1), (hasseDeriv i f).eval τ * (c - τ) ^ i := by
  have h := taylor_eval τ f (c - τ)
  rw [sub_add_cancel] at h
  rw [← h, eval_eq_sum_range' (n := f.natDegree + 1) (by rw [natDegree_taylor]; omega)]
  simp only [taylor_coeff]

theorem valuation_natCast_le_one (n : ℕ) : w (n : Ω) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (w.map_add _ _).trans (max_le ih (by simp))

theorem valuation_eval_lt_one_of_coeff_lt_one {P : Polynomial Ω} (hP : ∀ j, w (P.coeff j) < 1) {a : Ω} (ha : w a ≤ 1) :
    w (P.eval a) < 1 := by
  rw [eval_eq_sum_range]
  refine w.map_sum_lt one_ne_zero fun j _ => ?_
  rw [map_mul, map_pow]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (pow_le_one' ha j)) (hP j)

theorem isIntegral_of_monic_of_coeff_mem {F : IntermediateField k Ω} {p : Polynomial Ω} (hp : p.Monic)
    (hc : ∀ i, p.coeff i ∈ F) {x : Ω} (hx : p.eval x = 0) : IsIntegral F x := by
  have hl : p ∈ lifts (algebraMap F Ω) := by
    rw [lifts_iff_coeff_lifts]
    intro n; exact ⟨⟨_, hc n⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic hl hp
  exact ⟨q, hqm, by rw [← eval_map, hq]; exact hx⟩

theorem exists_isMonomial_mul_mem_of_hasMonomialDenominator {K : IntermediateField k Ω} (C : MonomialChart w K) {A A' : Subalgebra k Ω}
    (hA' : ∀ a ∈ A', C.HasMonomialDenominator A a) (p : ℕ → Ω) (hp : ∀ j, p j ∈ A') (S : Finset ℕ) :
    ∃ s ∈ A, C.IsMonomial s ∧ ∀ j ∈ S, p j * s ∈ A := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, A.one_mem, C.isMonomial_one, by simp⟩
  | insert j S hj ih =>
    obtain ⟨s, hs, hsm, hS⟩ := ih
    obtain ⟨b, hb, hbm, hpb⟩ := hA' _ (hp j)
    refine ⟨s * b, mul_mem hs hb, hsm.mul hbm, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · rw [mul_comm s b, ← mul_assoc]; exact mul_mem hpb hs
    · rw [← mul_assoc]; exact mul_mem (hS i hi) hb

theorem hasMonomialDenominator_of_isIntegral_of_le {K K' : IntermediateField k Ω} (C : MonomialChart w K') {A A' : Subalgebra k Ω}
    (hAA' : A ≤ A') (hA' : ∀ a ∈ A', C.HasMonomialDenominator A a) (hAK : A ≤ K.toSubalgebra)
    (hK : ∀ g ∈ K, IsIntegral A g → C.HasMonomialDenominator A g) {g : Ω} (hg : g ∈ K) (hgi : IsIntegral A' g) :
    C.HasMonomialDenominator A' g := by
  obtain ⟨p, hp, hc, hev⟩ := isIntegral_iff_exists_monic_coeff_mem.1 hgi
  obtain ⟨s, hs, hsm, hS⟩ := exists_isMonomial_mul_mem_of_hasMonomialDenominator C hA' (fun j => p.coeff j) hc (Finset.range p.natDegree)
  have hq : IsIntegral A (s * g) := by
    refine isIntegral_iff_exists_monic_coeff_mem.2 ⟨scaleRoots p s, (monic_scaleRoots_iff s).2 hp, fun j => ?_, ?_⟩
    · rw [coeff_scaleRoots]
      rcases lt_or_ge j p.natDegree with h | h
      · obtain ⟨m, hm⟩ : ∃ m, p.natDegree - j = m + 1 := ⟨p.natDegree - j - 1, by omega⟩
        rw [hm, pow_succ', ← mul_assoc]
        exact mul_mem (hS j (Finset.mem_range.2 h)) (pow_mem hs m)
      · rw [Nat.sub_eq_zero_of_le h, pow_zero, mul_one]
        rcases h.lt_or_eq with h | h
        · rw [coeff_eq_zero_of_natDegree_lt h]; exact A.zero_mem
        · rw [← h, hp.coeff_natDegree]; exact A.one_mem
    · have := scaleRoots_eval₂_mul (p := p) (RingHom.id Ω) g s
      simp only [RingHom.id_apply] at this
      rw [← eval, ← eval, hev, mul_zero] at this
      exact this
  obtain ⟨b, hb, hbm, hgb⟩ := hK _ (K.toSubalgebra.mul_mem (hAK hs) hg) hq
  refine ⟨s * b, hAA' (mul_mem hs hb), hsm.mul hbm, ?_⟩
  rw [← mul_assoc, mul_comm g s]
  exact hAA' hgb

end DescentOfAdjoinedRoot
end Desingularization.SemistableReduction.Charts
