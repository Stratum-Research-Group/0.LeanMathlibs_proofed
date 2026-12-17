import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.EquivariantVarietiesWithBoundary

open Polynomial

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.ToricMonomials

universe u

theorem exists_mul_mem_adjoin {kk κ : Type*} [Field kk] [Field κ] [Algebra kk κ] {S : Set κ} {c : κ}
    (hc : c ∈ IntermediateField.adjoin kk S) :
    ∃ d ∈ Algebra.adjoin kk S, d ≠ 0 ∧ d * c ∈ Algebra.adjoin kk S := by
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hc
  by_cases hs0 : s = 0
  · refine ⟨1, Subalgebra.one_mem _, one_ne_zero, ?_⟩
    rw [hs0, div_zero, mul_zero]; exact Subalgebra.zero_mem _
  · refine ⟨s, hs, hs0, ?_⟩
    rw [mul_div_cancel₀ _ hs0]; exact hr

theorem exists_common_mul {kk κ : Type*} [Field kk] [Field κ] [Algebra kk κ] {S : Set κ} (N : ℕ) (c : ℕ → κ)
    (hc : ∀ m, c m ∈ IntermediateField.adjoin kk S) :
    ∃ D ∈ Algebra.adjoin kk S, D ≠ 0 ∧ ∀ m < N, D * c m ∈ Algebra.adjoin kk S := by
  induction N with
  | zero => exact ⟨1, Subalgebra.one_mem _, one_ne_zero, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
  | succ N ih =>
    obtain ⟨D, hD, hD0, hDm⟩ := ih
    obtain ⟨d, hd, hd0, hdm⟩ := exists_mul_mem_adjoin (hc N)
    refine ⟨d * D, Subalgebra.mul_mem _ hd hD, mul_ne_zero hd0 hD0, fun m hm => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
    · rw [mul_assoc]; exact Subalgebra.mul_mem _ hd (hDm m hm)
    · rw [mul_comm d D, mul_assoc]; exact Subalgebra.mul_mem _ hD hdm

theorem exists_mvPolynomial_pderiv_ne_zero_of_isAlgebraic {kk κ : Type*} [Field kk] [Field κ] [Algebra kk κ] [CharZero kk] {d : ℕ} (w : Fin d → κ) (x : κ)
    (hx : IsAlgebraic (IntermediateField.adjoin kk (Set.range w)) x) :
    ∃ Q : MvPolynomial (Option (Fin d)) kk, MvPolynomial.aeval (fun o => Option.elim o x w) Q = 0 ∧
      MvPolynomial.aeval (fun o => Option.elim o x w) (MvPolynomial.pderiv none Q) ≠ 0 := by
  classical
  set E := IntermediateField.adjoin kk (Set.range w) with hE
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap kk E).injective
  have hint : IsIntegral E x := hx.isIntegral
  set p := minpoly E x with hp
  have hsep : p.Separable := (minpoly.irreducible hint).separable
  have hpx : Polynomial.aeval x p = 0 := minpoly.aeval E x
  have hdx := hsep.aeval_derivative_ne_zero hpx
  set N := p.natDegree + 1 with hN
  obtain ⟨D, hD, hD0, hDm⟩ := exists_common_mul (kk := kk) (S := Set.range w) N
    (fun m => ((p.coeff m : E) : κ)) (fun m => (p.coeff m).2)
  rw [Algebra.adjoin_range_eq_range_aeval] at hDm
  choose! P hP using hDm
  set G : κ[X] := ∑ m ∈ Finset.range N, Polynomial.C (MvPolynomial.aeval w (P m)) * Polynomial.X ^ m with hG
  have hGp : G = Polynomial.C D * p.map (algebraMap E κ) := by
    ext m
    rw [hG, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_map]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hm : m < N
    · rw [Finset.sum_eq_single m (fun b _ hb => if_neg (Ne.symm hb))
        (fun h => absurd (Finset.mem_range.2 hm) h), if_pos rfl]
      exact hP m hm
    · rw [Finset.sum_eq_zero (fun b hb => if_neg (fun h => hm (by rw [h]; exact Finset.mem_range.1 hb))),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, mul_zero]
  have hwx : ∀ Pm : MvPolynomial (Fin d) kk,
      MvPolynomial.aeval (fun o => Option.elim o x w) (MvPolynomial.rename some Pm) = MvPolynomial.aeval w Pm := by
    intro Pm
    rw [MvPolynomial.aeval_rename]; rfl
  set Q : MvPolynomial (Option (Fin d)) kk :=
    ∑ m ∈ Finset.range N, MvPolynomial.X none ^ m * MvPolynomial.rename some (P m) with hQ
  have hpd : ∀ Pm : MvPolynomial (Fin d) kk, MvPolynomial.pderiv none (MvPolynomial.rename some Pm) = 0 := by
    intro Pm
    apply MvPolynomial.pderiv_eq_zero_of_notMem_vars
    intro h
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (MvPolynomial.vars_rename some Pm h)
    exact Option.some_ne_none i hi
  refine ⟨Q, ?_, ?_⟩
  · have : MvPolynomial.aeval (fun o => Option.elim o x w) Q = G.eval x := by
      rw [hQ, hG, map_sum, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, map_pow, MvPolynomial.aeval_X, hwx, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      simp only [Option.elim]
      ring
    rw [this, hGp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map_algebraMap, hpx, mul_zero]
  · have : MvPolynomial.aeval (fun o => Option.elim o x w) (MvPolynomial.pderiv none Q) =
        (Polynomial.derivative G).eval x := by
      rw [hQ, hG, map_sum, map_sum, Polynomial.derivative_sum, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Derivation.leibniz, hpd, smul_zero, zero_add, Derivation.leibniz_pow, MvPolynomial.pderiv_X_self,
        Polynomial.derivative_C_mul_X_pow]
      have hxn : Option.elim (none : Option (Fin d)) x w = x := rfl
      simp only [smul_eq_mul, nsmul_eq_mul, mul_one, map_mul, map_pow, map_natCast, MvPolynomial.aeval_X, hwx,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_natCast, hxn]
      ring
    rw [this, hGp, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_map,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map_algebraMap]
    exact mul_ne_zero hD0 hdx

theorem trdeg_lt_alephZero_of_fg {k : Type u} [Field k] {vk : Valuation k NNReal} {K : Type u} [Field K] [Algebra k K]
    (A : Subalgebra vk.integer K) (hfg : A.FG) (hfrac : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) :
    Algebra.trdeg k K < Cardinal.aleph0 := by
  obtain ⟨s, hs⟩ := hfg
  set E := IntermediateField.adjoin k (s : Set K) with hE
  have hA : ∀ a ∈ A, a ∈ E := by
    intro a ha
    rw [← hs] at ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact IntermediateField.subset_adjoin k _ hx
    | algebraMap r => exact E.algebraMap_mem (r : k)
    | add x y _ _ hx hy => exact E.add_mem hx hy
    | mul x y _ _ hx hy => exact E.mul_mem hx hy
  have htop : E = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hfrac x
    exact E.div_mem (hA a ha) (hA b hb)
  have hfgE : (⊤ : IntermediateField k K).FG := htop ▸ IntermediateField.fg_adjoin_of_finite s.finite_toSet
  haveI : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp hfgE
  exact trdeg_lt_aleph0 k K

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.ToricMonomials
