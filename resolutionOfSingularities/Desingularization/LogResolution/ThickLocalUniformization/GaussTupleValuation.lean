import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ThickLocalUniformization.GaussTupleDefs
import Desingularization.LogResolution.ThickLocalUniformization.ThickComap
import Desingularization.LogResolution.FFiniteResolution.PBasis.RegularLocalizationPSpan
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisComponents
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ThickComponents
open scoped NNReal
open MvPolynomial

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.GaussTupleExponents
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

variable {p : ℕ} [hp : Fact p.Prime] {K K' : Type u} [Field K] [Field K'] [Algebra K K'] {N : ℕ}

noncomputable def exponentFinsupp (J : Fin N → Fin p) : Fin N →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (J i : ℕ)

theorem eq_and_eq_of_exponentFinsupp_add_nsmul_eq {J J' : Fin N → Fin p} {e e' : Fin N →₀ ℕ} (h : exponentFinsupp J' + p • e' = exponentFinsupp J + p • e) : J' = J ∧ e' = e := by
  have key : ∀ i, J' i = J i ∧ e' i = e i := by
    intro i
    have h1 : (J' i : ℕ) + p * e' i = J i + p * e i := by simpa [exponentFinsupp] using DFunLike.congr_fun h i
    have h2 := congrArg (· % p) h1
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (J i).2, Nat.mod_eq_of_lt (J' i).2] at h2
    refine ⟨Fin.ext h2, ?_⟩
    rw [h2] at h1
    exact Nat.eq_of_mul_eq_mul_left hp.out.pos (Nat.add_left_cancel h1)
  exact ⟨funext fun i => (key i).1, Finsupp.ext fun i => (key i).2⟩

theorem coeff_monomial_mul_pow [CharP K p] (J J' : Fin N → Fin p) (e : Fin N →₀ ℕ) (b : K) (P : MvPolynomial (Fin N) K) :
    coeff (exponentFinsupp J + p • e) (monomial (exponentFinsupp J') b * P ^ p) = if J' = J then b * coeff e P ^ p else 0 := by
  classical
  conv_lhs => rw [P.as_sum, sum_pow_char, Finset.mul_sum]
  simp only [monomial_pow, monomial_mul, coeff_sum, coeff_monomial]
  by_cases hJ : J' = J
  · subst hJ
    rw [if_pos rfl, Finset.sum_eq_single e]
    · rw [if_pos rfl]
    · intro e' _ hne
      exact if_neg fun h => hne (eq_and_eq_of_exponentFinsupp_add_nsmul_eq h).2
    · intro he
      rw [if_pos rfl, notMem_support_iff.1 he, zero_pow hp.out.ne_zero, mul_zero]
  · rw [if_neg hJ]
    exact Finset.sum_eq_zero fun e' _ => if_neg fun h => hJ (eq_and_eq_of_exponentFinsupp_add_nsmul_eq h).1

theorem coeff_sum_monomial_mul_pow [CharP K p] {ι : Type} [Fintype ι] (b : ι → K) (C : ι × (Fin N → Fin p) → MvPolynomial (Fin N) K)
    (J : Fin N → Fin p) (e : Fin N →₀ ℕ) :
    coeff (exponentFinsupp J + p • e) (∑ z, monomial (exponentFinsupp z.2) (b z.1) * C z ^ p) = ∑ i, b i * coeff e (C (i, J)) ^ p := by
  classical
  rw [coeff_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [coeff_monomial_mul_pow]
  rw [Finset.sum_ite_eq' Finset.univ J, if_pos (Finset.mem_univ _)]

theorem aeval_monomial_exponentFinsupp (a : Fin N → K') (J : Fin N → Fin p) (b : K) :
    aeval a (monomial (exponentFinsupp J) b) = algebraMap K K' b * pMonomial p a J := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp [exponentFinsupp, pMonomial]

theorem exists_aeval_eq_mul_of_adjoin_eq_top (a : Fin N → K') (hg : IntermediateField.adjoin K (Set.range a) = ⊤) {ι : Type} [Fintype ι] (c : ι → K') :
    ∃ (q : K') (C : ι → MvPolynomial (Fin N) K), q ≠ 0 ∧ ∀ z, aeval a (C z) = q * c z := by
  classical
  have h : ∀ z, ∃ (P Q : MvPolynomial (Fin N) K), aeval a Q ≠ 0 ∧ aeval a P = aeval a Q * c z := by
    intro z
    have hz : c z ∈ IntermediateField.adjoin K (Set.range a) := hg ▸ IntermediateField.mem_top
    obtain ⟨P, Q, h⟩ := (IntermediateField.mem_adjoin_range_iff K a _).1 hz
    by_cases hQ : aeval a Q = 0
    · exact ⟨0, 1, by simp, by simp [h, hQ]⟩
    · exact ⟨P, Q, hQ, by rw [h]; field_simp⟩
  choose P Q hQ hPQ using h
  refine ⟨∏ z, aeval a (Q z), fun z => P z * ∏ y ∈ Finset.univ.erase z, Q y, Finset.prod_ne_zero_iff.2 fun z _ => hQ z,
    fun z => ?_⟩
  rw [map_mul, map_prod, hPQ, ← Finset.mul_prod_erase Finset.univ (fun y => aeval a (Q y)) (Finset.mem_univ z)]
  ring

variable {v : Valuation K' ℝ≥0} {a : Fin N → K'} {r : Fin N → ℝ≥0}

theorem mul_valuation_aeval_pow_le_valuation_aeval_sum [CharP K p] (hG : IsGaussTuple K v a r) {ι : Type} [Fintype ι] (b : ι → K) (c : ℝ≥0)
    (hc : ∀ (x : ι → K) i, c * v (algebraMap K K' (x i)) ^ p ≤ v (algebraMap K K' (∑ j, b j * x j ^ p)))
    (C : ι × (Fin N → Fin p) → MvPolynomial (Fin N) K) (i : ι) (J : Fin N → Fin p) :
    c * (∏ l, r l ^ (J l : ℕ)) * v (aeval a (C (i, J))) ^ p ≤
      v (aeval a (∑ z, monomial (exponentFinsupp z.2) (b z.1) * C z ^ p)) := by
  classical
  set S := v (aeval a (∑ z, monomial (exponentFinsupp z.2) (b z.1) * C z ^ p))
  have hterm : ∀ e, c * (∏ l, r l ^ (J l : ℕ)) * v (aeval a (monomial e (coeff e (C (i, J))))) ^ p ≤ S := by
    intro e
    have h1 := hG.2 (∑ z, monomial (exponentFinsupp z.2) (b z.1) * C z ^ p) (exponentFinsupp J + p • e)
    rw [coeff_sum_monomial_mul_pow] at h1
    have h2 := hc (fun j => coeff e (C (j, J))) i
    refine le_trans (le_of_eq ?_) ((mul_le_mul_left h2 _).trans h1)
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), map_mul, map_prod]
    simp only [map_pow, hG.1, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, exponentFinsupp,
      Finsupp.coe_equivFunOnFinite_symm, pow_add, Finset.prod_mul_distrib, mul_pow, ← Finset.prod_pow, ← pow_mul,
      mul_comm p]
    ring
  by_cases h0 : C (i, J) = 0
  · simp [h0, hp.out.ne_zero]
  obtain ⟨e, -, he⟩ := Finset.exists_max_image (C (i, J)).support
    (fun e => v (aeval a (monomial e (coeff e (C (i, J)))))) (support_nonempty.2 h0)
  refine le_trans ?_ (hterm e)
  gcongr
  conv_lhs => rw [(C (i, J)).as_sum, map_sum]
  exact v.map_sum_le he

theorem mul_valuation_pow_le_valuation_sum_of_isGaussTuple [CharP K p] (hG : IsGaussTuple K v a r) (hg : IntermediateField.adjoin K (Set.range a) = ⊤)
    {ι : Type} [Fintype ι] (b : ι → K) (c : ℝ≥0)
    (hc : ∀ (x : ι → K) i, c * v (algebraMap K K' (x i)) ^ p ≤ v (algebraMap K K' (∑ j, b j * x j ^ p)))
    (A : ι × (Fin N → Fin p) → K') (i : ι) (J : Fin N → Fin p) :
    c * (∏ l, r l ^ (J l : ℕ)) * v (A (i, J)) ^ p ≤ v (∑ z, algebraMap K K' (b z.1) * pMonomial p a z.2 * A z ^ p) := by
  obtain ⟨q, C, hq, hC⟩ := exists_aeval_eq_mul_of_adjoin_eq_top a hg A
  have h := mul_valuation_aeval_pow_le_valuation_aeval_sum hG b c hc C i J
  have e : aeval a (∑ z, monomial (exponentFinsupp z.2) (b z.1) * C z ^ p) =
      q ^ p * ∑ z, algebraMap K K' (b z.1) * pMonomial p a z.2 * A z ^ p := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_mul, map_pow, aeval_monomial_exponentFinsupp, hC]; ring
  rw [e, hC, map_mul, map_mul, map_pow, mul_pow] at h
  have hq' : 0 < v q ^ p := pow_pos (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff v).2 hq)) _
  refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) h) hq'
  ring

theorem eq_zero_of_sum_pMonomial_mul_pow_eq_zero [CharP K p] (hr : ∀ i, 0 < r i) (hG : IsGaussTuple K v a r) (hg : IntermediateField.adjoin K (Set.range a) = ⊤)
    {ι : Type} [Fintype ι] (b : ι → K) (hb : ∀ x : ι → K, ∑ j, b j * x j ^ p = 0 → ∀ i, x i = 0)
    (A : ι × (Fin N → Fin p) → K') (h0 : ∑ z, algebraMap K K' (b z.1) * pMonomial p a z.2 * A z ^ p = 0) (z) : A z = 0 := by
  obtain ⟨q, C, hq, hC⟩ := exists_aeval_eq_mul_of_adjoin_eq_top a hg A
  have e : aeval a (∑ z, monomial (exponentFinsupp z.2) (b z.1) * C z ^ p) = 0 := by
    rw [← mul_zero (q ^ p), ← h0, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_mul, map_pow, aeval_monomial_exponentFinsupp, hC]; ring
  have hz : C z = 0 := by
    ext e'
    have h1 := hG.2 (∑ z, monomial (exponentFinsupp z.2) (b z.1) * C z ^ p) (exponentFinsupp z.2 + p • e')
    rw [e, coeff_sum_monomial_mul_pow, map_zero, nonpos_iff_eq_zero, mul_eq_zero] at h1
    rcases h1 with h1 | h1
    · rw [Valuation.zero_iff, map_eq_zero] at h1
      exact hb _ h1 z.1
    · exact absurd h1 (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hr i).ne')
  have := hC z
  rw [hz, map_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left hq

end Desingularization.LogResolution.ThickLocalUniformization.GaussTupleExponents
