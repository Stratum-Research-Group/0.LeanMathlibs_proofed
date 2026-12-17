import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.ValuativeIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.ValuativeIntegralClosureSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IntegralEquations
open NNReal Polynomial

universe u

section

section
variable {A : Type u} [CommRing A] (I : Ideal A)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IsIntegralEquation (n : ℕ) (P : A[X]) : Prop :=
  (∀ k, n < k → P.coeff k = 0) ∧ P.coeff n = 1 ∧ ∀ k ≤ n, P.coeff k ∈ I ^ (n - k)

variable {I}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.isIntegralEquation_one : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IsIntegralEquation I 0 1 := by
  refine ⟨fun k hk => ?_, by simp, fun k hk => by simp⟩
  rw [coeff_one, if_neg (by omega)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.isIntegralEquation_X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IsIntegralEquation I 1 X := by
  refine ⟨fun k hk => ?_, by simp, fun k hk => ?_⟩
  · rw [coeff_X, if_neg (by omega)]
  · rcases Nat.eq_zero_or_pos k with rfl | hk'
    · rw [coeff_X, if_neg (by omega)]; exact Ideal.zero_mem _
    · rw [show k = 1 by omega]; simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.isIntegralEquation_mul {m n : ℕ} {P Q : A[X]} (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IsIntegralEquation I m P) (hQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IsIntegralEquation I n Q) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IsIntegralEquation I (m + n) (P * Q) := by
  refine ⟨fun k hk => ?_, ?_, fun k hk => ?_⟩
  · rw [coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h1 : m < x.1
    · rw [hP.1 _ h1, zero_mul]
    · rw [hQ.1 x.2 (by omega), mul_zero]
  · rw [coeff_mul, Finset.sum_eq_single (m, n)]
    · rw [hP.2.1, hQ.2.1, one_mul]
    · intro x hx hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      by_cases h1 : m < x.1
      · rw [hP.1 _ h1, zero_mul]
      · have h2 : n < x.2 := by
          by_contra h2
          exact hne (Prod.ext (by simp only; omega) (by simp only; omega))
        rw [hQ.1 _ h2, mul_zero]
    · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (rfl : m + n = m + n)) h
  · rw [coeff_mul]
    refine Ideal.sum_mem _ fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h1 : m < x.1
    · rw [hP.1 _ h1, zero_mul]; exact Ideal.zero_mem _
    by_cases h2 : n < x.2
    · rw [hQ.1 _ h2, mul_zero]; exact Ideal.zero_mem _
    have := Ideal.mul_mem_mul (hP.2.2 x.1 (by omega)) (hQ.2.2 x.2 (by omega))
    rw [← pow_add] at this
    exact Ideal.pow_le_pow_right (by omega) this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.isIntegralEquation_prod {ι : Type u} (s : Finset ι) (n : ι → ℕ) (P : ι → A[X]) (h : ∀ i ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IsIntegralEquation I (n i) (P i)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IsIntegralEquation I (∑ i ∈ s, n i) (∏ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.isIntegralEquation_one : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IsIntegralEquation I 0 1)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.isIntegralEquation_mul (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.isIntegralEquation_pow {n : ℕ} {P : A[X]} (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IsIntegralEquation I n P) (N : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IsIntegralEquation I (n * N) (P ^ N) := by
  induction N with
  | zero => simpa using (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.isIntegralEquation_one : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IsIntegralEquation I 0 1)
  | succ N ih => rw [pow_succ, Nat.mul_succ]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.isIntegralEquation_mul ih hP

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.eval_of_isIntegralEquation {n : ℕ} {P : A[X]} (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IsIntegralEquation I n P) (f : A) :
    P.eval f = f ^ n + ∑ i ∈ Finset.range n, P.coeff i * f ^ i := by
  have hdeg : P.natDegree < n + 1 := Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.2 hP.1)
  rw [eval_eq_sum_range' hdeg, Finset.sum_range_succ, hP.2.1, one_mul, add_comm]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.integralOver_of_isIntegralEquation {n : ℕ} (hn : 0 < n) {P : A[X]} (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IsIntegralEquation I n P) {f : A} (h0 : P.eval f = 0) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IsIntegralOverIdeal I f := by
  classical
  refine ⟨n, fun j => if j ≤ n then P.coeff (n - j) else 0, hn, fun j => ?_, ?_⟩
  · dsimp only
    split_ifs with hj
    · have := hP.2.2 (n - j) (Nat.sub_le n j)
      rwa [Nat.sub_sub_self hj] at this
    · exact Ideal.zero_mem _
  · refine Eq.trans ?_ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.eval_of_isIntegralEquation hP f).symm.trans h0)
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    dsimp only
    rw [if_pos (Nat.sub_le n i), Nat.sub_sub_self hi'.le]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.integralEquationPoly (n : ℕ) (c : ℕ → A) : A[X] := X ^ n + ∑ i ∈ Finset.range n, C (c (n - i)) * X ^ i

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.coeff_integralEquationPoly (n : ℕ) (c : ℕ → A) (k : ℕ) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.integralEquationPoly n c).coeff k = (if k = n then 1 else 0) + (if k < n then c (n - k) else 0) := by
  classical
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.integralEquationPoly, coeff_add, coeff_X_pow, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.isIntegralEquation_integralEquationPoly (n : ℕ) (c : ℕ → A) (hc : ∀ i, c i ∈ I ^ i) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IsIntegralEquation I n (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.integralEquationPoly n c) := by
  refine ⟨fun k hk => ?_, ?_, fun k hk => ?_⟩
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.coeff_integralEquationPoly, if_neg (by omega), if_neg (by omega), add_zero]
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.coeff_integralEquationPoly, if_pos rfl, if_neg (lt_irrefl n), add_zero]
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.coeff_integralEquationPoly]
    rcases Nat.lt_or_ge k n with h | h
    · rw [if_neg (by omega), if_pos h, zero_add]; exact hc _
    · rw [if_pos (by omega), if_neg (by omega), add_zero, show n - k = 0 by omega]
      simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.eval_integralEquationPoly (n : ℕ) (c : ℕ → A) (f : A) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.integralEquationPoly n c).eval f = f ^ n + ∑ i ∈ Finset.range n, c (n - i) * f ^ i := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.integralEquationPoly, eval_finsetSum]

end

section
variable {A : Type u} [CommRing A]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.exists_minimalPrime_not_integralOver_quotient [IsNoetherianRing A] (I : Ideal A) (f : A)
    (hf : ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IsIntegralOverIdeal I f) :
    ∃ q ∈ minimalPrimes A, ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IsIntegralOverIdeal (I.map (Ideal.Quotient.mk q)) (Ideal.Quotient.mk q f) := by
  classical
  by_contra hcon
  push Not at hcon
  have hq : ∀ q ∈ minimalPrimes A, ∃ n : ℕ, ∃ P : A[X], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IsIntegralEquation I n P ∧ P.eval f ∈ q := by
    intro q hqm
    obtain ⟨n, c, -, hc, heq⟩ := hcon q hqm
    have hc' : ∀ i, ∃ d ∈ I ^ i, Ideal.Quotient.mk q d = c i := fun i => by
      have := hc i
      rw [← Ideal.map_pow] at this
      exact (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 this
    choose d hd hdc using hc'
    refine ⟨n, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.integralEquationPoly n d, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.isIntegralEquation_integralEquationPoly n d hd, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.eval_integralEquationPoly, map_add, map_sum, map_pow]
    simp only [map_mul, map_pow, hdc]
    exact heq
  choose! nn PP hPP using hq
  have hfin := minimalPrimes.finite_of_isNoetherianRing A
  set S := hfin.toFinset
  have hmem : ∏ q ∈ S, (PP q).eval f ∈ nilradical A := by
    rw [nilradical, ← Ideal.sInf_minimalPrimes]
    refine Submodule.mem_sInf.2 fun q hq => ?_
    obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem (fun q => (PP q).eval f) (hfin.mem_toFinset.2 hq)
    rw [he]
    exact Ideal.mul_mem_right _ _ (hPP q hq).2
  obtain ⟨N, hN⟩ := mem_nilradical.1 hmem
  have hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IsIntegralEquation I (1 + (∑ q ∈ S, nn q) * N) (X * (∏ q ∈ S, PP q) ^ N) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.isIntegralEquation_mul _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.isIntegralEquation_X (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.isIntegralEquation_pow (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.isIntegralEquation_prod S nn PP fun q hq => (hPP q (hfin.mem_toFinset.1 hq)).1) N)
  refine hf (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.integralOver_of_isIntegralEquation (by omega) hG ?_)
  rw [eval_mul, eval_pow, eval_prod, hN, mul_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.exists_valuation_of_not_integralOver [IsNoetherianRing A] (I : Ideal A) (f : A) (hf : ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IsIntegralOverIdeal I f) :
    ∃ w : Valuation A ℝ≥0, (∀ a, w a ≤ 1) ∧ w.supp ∈ minimalPrimes A ∧
      ∃ c : ℝ≥0, c < w f ∧ ∀ a ∈ I, w a ≤ c := by
  obtain ⟨q, hqm, hq⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.exists_minimalPrime_not_integralOver_quotient I f hf
  have : q.IsPrime := hqm.1.1
  obtain ⟨w, h1, h0, c, hc, hI⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.exists_valuation_of_not_isIntegralOverIdeal (I.map (Ideal.Quotient.mk q)) (Ideal.Quotient.mk q f) hq
  let φ : A →+* FractionRing (A ⧸ q) :=
    (algebraMap (A ⧸ q) (FractionRing (A ⧸ q))).comp (Ideal.Quotient.mk q)
  refine ⟨w.comap φ, fun a => h1 _, ?_, c, hc, fun a ha => hI _ (Ideal.mem_map_of_mem _ ha)⟩
  have hs : (w.comap φ).supp = q := by
    ext a
    rw [Valuation.mem_supp_iff, Valuation.comap_apply]
    constructor
    · intro h
      have h' := h0 _ h
      rw [RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _),
        Ideal.Quotient.eq_zero_iff_mem] at h'
      exact h'
    · intro h
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 h, map_zero, map_zero]
  rw [hs]
  exact hqm

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IntegralEquations
