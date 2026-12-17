import Desingularization.LogResolution.StableChartRefinement.GroundFieldCorank
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions
section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {K : IntermediateField k Ω}

theorem finSuccEquiv_rename_succ {R : Type u} [CommRing R] {n : ℕ} (p : MvPolynomial (Fin n) R) :
    MvPolynomial.finSuccEquiv R n (MvPolynomial.rename Fin.succ p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, MvPolynomial.rename_X, hp, MvPolynomial.finSuccEquiv_X_succ]

theorem isGaussTuple_tail {N : ℕ} {a : Fin (N + 1) → Ω} (hG : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.IsGaussTuple w K a) : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.IsGaussTuple w K (Fin.tail a) := by
  refine ⟨fun i => hG.1 i.succ, fun P d => ?_⟩
  have h := hG.2 (MvPolynomial.rename Fin.succ P) (d.cons 0)
  rw [← MvPolynomial.finSuccEquiv_coeff_coeff, finSuccEquiv_rename_succ, MvPolynomial.aeval_rename, Fin.prod_univ_succ] at h
  simp only [Finsupp.cons_zero, Finsupp.cons_succ, pow_zero, one_mul, coeff_C_zero] at h
  exact h

theorem isGaussVariable_head_of_isGaussTuple {N : ℕ} {a : Fin (N + 1) → Ω} (hG : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.IsGaussTuple w K a) :
    IsGaussVariable w (K ⊔ adjoin k (Set.range (Fin.tail a))) (a 0) := by
  classical
  refine ⟨hG.1 0, fun G hGK i => ?_⟩
  let evt : MvPolynomial (Fin N) K →ₐ[K] Ω := MvPolynomial.aeval (Fin.tail a)
  have key : ∀ j, ∃ P Q : MvPolynomial (Fin N) K, evt Q ≠ 0 ∧ G.coeff j = evt P / evt Q := by
    intro j
    obtain ⟨P, Q, hPQ⟩ := exists_eq_aeval_div_aeval (K := K) rfl (hGK j)
    by_cases hQ : evt Q = 0
    · exact ⟨0, 1, by simp, by rw [hPQ, show MvPolynomial.aeval (Fin.tail a) Q = 0 from hQ]; simp⟩
    · exact ⟨P, Q, hQ, hPQ⟩
  choose P Q hQ hPQ using key
  by_cases hid : G.natDegree < i
  · rw [G.coeff_eq_zero_of_natDegree_lt hid, map_zero, zero_mul]; exact bot_le
  have hiT : i ∈ Finset.range (G.natDegree + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le (not_lt.1 hid))
  set T := Finset.range (G.natDegree + 1) with hT
  let Pt : ℕ → MvPolynomial (Fin N) K := fun j => P j * ∏ l ∈ T.erase j, Q l
  have hQt : evt (∏ j ∈ T, Q j) ≠ 0 := by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun j _ => hQ j
  have hcoef : ∀ j ∈ T, G.coeff j * evt (∏ j ∈ T, Q j) = evt (Pt j) := by
    intro j hj
    have hQj := hQ j
    simp only [Pt, map_mul, map_prod]
    rw [← Finset.mul_prod_erase T (fun l => evt (Q l)) hj, hPQ j]
    field_simp
  let F : MvPolynomial (Fin (N + 1)) K := ∑ j ∈ T, MvPolynomial.rename Fin.succ (Pt j) * MvPolynomial.X 0 ^ j
  have hFev : MvPolynomial.aeval a F = evt (∏ j ∈ T, Q j) * G.eval (a 0) := by
    rw [eval_eq_sum_range, Finset.mul_sum]
    simp only [F, map_sum, map_mul, map_pow, MvPolynomial.aeval_rename, MvPolynomial.aeval_X]
    refine Finset.sum_congr rfl fun j hj => ?_
    change evt (Pt j) * a 0 ^ j = _
    rw [← hcoef j hj]; ring
  have hFc : ∀ m : Fin N →₀ ℕ, F.coeff (m.cons i) = (Pt i).coeff m := by
    intro m
    rw [← MvPolynomial.finSuccEquiv_coeff_coeff]
    simp only [F, map_sum, map_mul, map_pow, finSuccEquiv_rename_succ, MvPolynomial.finSuccEquiv_X_zero,
      Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i (fun j _ hji => if_neg (Ne.symm hji)) (fun h => absurd hiT h), if_pos rfl]
  have hP : w (evt (Pt i)) * w (a 0) ^ i ≤ w (MvPolynomial.aeval a F) := by
    by_cases h0 : evt (Pt i) = 0
    · rw [h0, map_zero, zero_mul]; exact bot_le
    obtain ⟨m, hm, -⟩ := exists_dominant_monomialTerm_of_isGaussTuple (isGaussTuple_tail hG) h0
    have := hG.2 F (m.cons i)
    rw [hFc, Fin.prod_univ_succ] at this
    refine le_of_eq_of_le ?_ this
    rw [show w (evt (Pt i)) = _ from hm]
    simp [monomialTerm, valuation_laurentMonomial, Fin.tail, mul_comm, mul_left_comm, mul_assoc]
  have hw0 : w (evt (∏ j ∈ T, Q j)) ≠ 0 := (map_ne_zero w).2 hQt
  refine le_of_mul_le_mul_right ?_ (pos_iff_ne_zero.2 hw0)
  rw [mul_right_comm, ← map_mul, hcoef i hiT, ← map_mul, mul_comm (G.eval _), ← hFev]; exact hP
end

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Desingularization.LogResolution.IsPerfectPrimeField k]
  {κ : Subfield Ω} {K : IntermediateField k Ω}

theorem corank_adjoinTuple_eq_and_exists_chart {C : ValuationChart (normValuation Ω) K} (h : C.IsCenterOfFiniteType κ) : ∀ {N : ℕ} {a : Fin N → Ω}, Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.IsGaussTuple (normValuation Ω) K a →
    corank κ (adjoinTuple K a) = corank κ K ∧ ∃ C' : ValuationChart (normValuation Ω) (adjoinTuple K a), C'.IsCenterOfFiniteType κ := by
  intro N
  induction N with
  | zero =>
    intro a _
    have : adjoinTuple K a = K := by simp [adjoinTuple, Set.range_eq_empty]
    rw [this]; exact ⟨rfl, C, h⟩
  | succ n ih =>
    intro a hG
    obtain ⟨h1, C', h2⟩ := ih (isGaussTuple_tail hG)
    have e : adjoinTuple K a = adjoinTuple K (Fin.tail a) ⊔ k⟮a 0⟯ := by
      rw [adjoinTuple, adjoinTuple, sup_assoc, ← adjoin_union, Fin.range_fin_succ, Set.union_singleton]
    obtain ⟨h3, h4⟩ := corank_sup_adjoin_of_isGaussVariable h2 (isGaussVariable_head_of_isGaussTuple hG)
    rw [e]; exact ⟨h3.trans h1, h4⟩

theorem corank_adjoinTuple_eq {C : ValuationChart (normValuation Ω) K} (h : C.IsCenterOfFiniteType κ) {N : ℕ} {a : Fin N → Ω} {r : Fin N → ℝ≥0} (hr : ∀ i, 0 < r i)
    (hG : IsGaussTuple (normValuation Ω) K.val a r) : corank κ (adjoinTuple K a) = corank κ K := (corank_adjoinTuple_eq_and_exists_chart h (isGaussTuple_of_isGaussTuple_of_pos hr hG)).1

end Desingularization.LogResolution.PushedBall
