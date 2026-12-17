import Desingularization.SemistableReduction.ChartsOfValuations.ProductChartUnimodular
import Desingularization.SemistableReduction.ChartsOfValuations.NewtonIteration
import Desingularization.SemistableReduction.ChartsOfValuations.ValuationIndependence
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts.ProductChart
open Desingularization.SemistableReduction.LocalMonomialization

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem valuation_term_le_sum_of_isGaussVariable {K : IntermediateField k Ω} {a : Ω} (hG : IsGaussVariable w K a) (N : ℕ) (f : ℕ → ℕ)
    (hf : ∀ i ≤ N, ∀ j ≤ N, f i = f j → i = j) (c : ℕ → Ω) (hc : ∀ j, c j ∈ K)
    {i : ℕ} (hi : i ≤ N) : w (c i) * w a ^ f i ≤ w (∑ j ∈ Finset.range (N + 1), c j * a ^ f j) := by
  classical
  set G : Polynomial Ω := ∑ j ∈ Finset.range (N + 1), Polynomial.C (c j) * X ^ f j with hGdef
  have hcoef : ∀ m, G.coeff m = ∑ j ∈ Finset.range (N + 1), if m = f j then c j else 0 := by
    intro m; simp [G, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  have hK : ∀ m, G.coeff m ∈ K := fun m => by
    rw [hcoef]; exact sum_mem fun j _ => by split_ifs; exacts [hc j, zero_mem _]
  have hfi : G.coeff (f i) = c i := by
    rw [hcoef, Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      rw [if_neg]
      intro h
      exact hji (hf j (by simp at hj; omega) i hi h.symm)
    · intro h; simp at h; omega
  have hev : G.eval a = ∑ j ∈ Finset.range (N + 1), c j * a ^ f j := by
    simp [G, Polynomial.eval_finsetSum]
  have := hG.2 G hK (f i)
  rwa [hfi, hev] at this

theorem valuation_coeff_le_eval_pow_mul_of_isGaussVariable {K : IntermediateField k Ω} {a : Ω} (hG : IsGaussVariable w K a) {n : ℕ} (hn : 0 < n) {h : Ω}
    (hh : h ∈ K) (hz : w (a ^ n * h) = 1) (H : Polynomial Ω) (hH : ∀ i, H.coeff i ∈ K) (i : ℕ) :
    w (H.coeff i) ≤ w (H.eval (a ^ n * h)) := by
  rcases le_or_gt i H.natDegree with hi | hi
  · have e : H.eval (a ^ n * h) = ∑ j ∈ Finset.range (H.natDegree + 1), (H.coeff j * h ^ j) * a ^ (n * j) := by
      rw [Polynomial.eval_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, ← pow_mul]; ring
    have := valuation_term_le_sum_of_isGaussVariable hG H.natDegree (fun j => n * j)
      (fun i _ j _ hij => Nat.eq_of_mul_eq_mul_left hn hij) (fun j => H.coeff j * h ^ j)
      (fun j => mul_mem (hH j) (pow_mem hh j)) hi
    rw [← e] at this
    calc w (H.coeff i) = w (H.coeff i) * (w (a ^ n * h)) ^ i := by rw [hz, one_pow, mul_one]
      _ = w (H.coeff i * h ^ i) * w a ^ (n * i) := by
          simp only [map_mul, map_pow, mul_pow, pow_mul]; ring
      _ ≤ _ := this
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, map_zero]; exact zero_le

theorem valuation_coeff_le_eval_div_pow_of_isGaussVariable {K : IntermediateField k Ω} {a : Ω} (hG : IsGaussVariable w K a) {n : ℕ} (hn : 0 < n) {h : Ω}
    (hh : h ∈ K) (hz : w (h / a ^ n) = 1) (H : Polynomial Ω) (hH : ∀ i, H.coeff i ∈ K) (i : ℕ) :
    w (H.coeff i) ≤ w (H.eval (h / a ^ n)) := by
  have ha : a ≠ 0 := hG.1
  have hwa : 0 < w a := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 ha)
  have hwh : w h = w a ^ n := by
    rw [map_div₀, map_pow] at hz
    exact (div_eq_one_iff_eq (pow_pos hwa n).ne').1 hz
  rcases le_or_gt i H.natDegree with hi | hi
  · set N := H.natDegree
    have e : a ^ (n * N) * H.eval (h / a ^ n) =
        ∑ j ∈ Finset.range (N + 1), (H.coeff j * h ^ j) * a ^ (n * (N - j)) := by
      rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjN : j ≤ N := by simp at hj; omega
      have : a ^ (n * N) = a ^ (n * (N - j)) * (a ^ n) ^ j := by
        rw [← pow_mul, ← pow_add]; congr 1
        rw [← Nat.mul_add]; congr 1; omega
      rw [this, div_pow]
      field_simp
    have := valuation_term_le_sum_of_isGaussVariable hG N (fun j => n * (N - j))
      (fun i hi j hj hij => by
        have := Nat.eq_of_mul_eq_mul_left hn hij
        omega) (fun j => H.coeff j * h ^ j) (fun j => mul_mem (hH j) (pow_mem hh j)) hi
    rw [← e] at this
    have hpos : 0 < w a ^ (n * N) := pow_pos hwa _
    refine le_of_mul_le_mul_left ?_ hpos
    calc w a ^ (n * N) * w (H.coeff i) = w (H.coeff i * h ^ i) * w a ^ (n * (N - i)) := by
          rw [map_mul, map_pow, hwh, ← pow_mul, mul_assoc, ← pow_add, mul_comm]
          congr 2
          rw [← Nat.mul_add]; congr 1; omega
      _ ≤ _ := this
      _ = _ := by rw [map_mul, map_pow]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, map_zero]; exact zero_le

theorem aeval_mem_subalgebra {s : ℕ} {W : Fin s → Ω} (S : Subalgebra k Ω) (hW : ∀ l, W l ∈ S)
    (p : MvPolynomial (Fin s) k) : MvPolynomial.aeval W p ∈ S := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.aeval_C]; exact S.algebraMap_mem c
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p l hp => rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp (hW l)

theorem algebraicIndependent_residues_snoc_of_isGaussVariable (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) {K : IntermediateField k Ω}
    {s : ℕ} {W : Fin s → Ω} (hW : Desingularization.AlgebraicIndependentResidues k w W) (hWK : ∀ l, W l ∈ K) (hW1 : ∀ l, w (W l) ≤ 1)
    {z : Ω} (hz : w z = 1)
    (hg : ∀ H : Polynomial Ω, (∀ i, H.coeff i ∈ K) → ∀ i, w (H.coeff i) ≤ w (H.eval z)) :
    Desingularization.AlgebraicIndependentResidues k w (Fin.snoc (α := fun _ => Ω) W z) := by
  classical
  intro P hP
  set φ : MvPolynomial (Fin s) k →ₐ[k] Ω := MvPolynomial.aeval W
  have hcomp : ∀ P' : MvPolynomial (Fin (s + 1)) k, MvPolynomial.aeval (Fin.cons z W : Fin (s + 1) → Ω) P' =
      ((Polynomial.eval₂AlgHom φ z (fun _ => Commute.all _ _)).comp
        (MvPolynomial.finSuccEquiv k s).toAlgHom) P' := by
    intro P'
    congr 1
    refine MvPolynomial.algHom_ext fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [MvPolynomial.finSuccEquiv_X_zero]
    · simp [MvPolynomial.finSuccEquiv_X_succ, φ]
  set P' := MvPolynomial.rename (finRotate (s + 1)) P
  have hP' : P' ≠ 0 := fun h => hP (MvPolynomial.rename_injective _ (finRotate (s + 1)).injective
    (by rw [map_zero]; exact h))
  have e1 : MvPolynomial.aeval (Fin.snoc (α := fun _ => Ω) W z) P =
      MvPolynomial.aeval (Fin.cons z W : Fin (s + 1) → Ω) P' := by
    rw [MvPolynomial.aeval_rename, Fin.snoc_eq_cons_rotate]; rfl
  set Q := MvPolynomial.finSuccEquiv k s P'
  have hQ : Q ≠ 0 := fun h => hP' ((MvPolynomial.finSuccEquiv k s).injective (by rw [map_zero]; exact h))
  set H : Polynomial Ω := Q.map φ.toRingHom
  have e2 : MvPolynomial.aeval (Fin.snoc (α := fun _ => Ω) W z) P = H.eval z := by
    rw [e1, hcomp, Polynomial.eval_map]; rfl
  have hHc : ∀ m, H.coeff m = φ (Q.coeff m) := fun m => Polynomial.coeff_map _ _
  have hHK : ∀ m, H.coeff m ∈ K := fun m => by
    rw [hHc]; exact aeval_mem_subalgebra K.toSubalgebra hWK _
  have hH1 : ∀ m, w (H.coeff m) ≤ 1 := fun m => by
    rw [hHc]; exact aeval_mem_subalgebra (valuationSubalgebra hw) hW1 _
  obtain ⟨m, hm⟩ : ∃ m, Q.coeff m ≠ 0 := by
    by_contra h; push Not at h; exact hQ (Polynomial.ext fun m => by simp [h m])
  rw [e2]
  refine le_antisymm (valuation_eval_le_one hH1 hz.le) ?_
  have := hg H hHK m
  rwa [hHc, hW _ hm] at this

end Desingularization.SemistableReduction.Charts.ProductChart
