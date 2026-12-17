import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.TaylorPolydiscs.DepthFiltration
namespace Desingularization.SemistableReduction.UniversalPolydiscs.UnipotentInvariants

open Polynomial

section
variable {κ A : Type*} [Field κ] [CommRing A] [Algebra κ A]

theorem dual_apply_mul_algebraMap (l : Module.Dual κ A) (c : A) (r : κ) : l (c * algebraMap κ A r) = l c * r := by
  rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem eval_map_dual_eq_dual_eval {σ : Type*} [Fintype σ] (l : Module.Dual κ A) (Q : MvPolynomial σ A) (z : σ → κ) :
    MvPolynomial.eval z (∑ d ∈ Q.support, MvPolynomial.monomial d (l (Q.coeff d))) =
      l (MvPolynomial.eval (fun i => algebraMap κ A (z i)) Q) := by
  rw [map_sum]
  conv_rhs => rw [MvPolynomial.eval_eq, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod]
  simp only [← map_pow, ← map_prod]
  rw [dual_apply_mul_algebraMap]

theorem eq_zero_of_forall_eval_algebraMap_eq_zero [Infinite κ] (P : A[X]) (h : ∀ t : κ, P.eval (algebraMap κ A t) = 0) :
    P = 0 := by
  apply Polynomial.ext
  intro j
  rw [Polynomial.coeff_zero]
  apply (Module.forall_dual_apply_eq_zero_iff κ _).1
  intro l
  set Pl : κ[X] := ∑ i ∈ Finset.range (P.natDegree + 1), monomial i (l (P.coeff i)) with hPl
  have h0 : Pl = 0 := by
    refine Polynomial.funext fun t => ?_
    have ht := congrArg l (h t)
    rw [eval_eq_sum_range, map_sum, map_zero] at ht
    rw [hPl, eval_finsetSum, eval_zero, ← ht]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_monomial, ← map_pow, dual_apply_mul_algebraMap]
  by_cases hj : j ≤ P.natDegree
  · have := congrArg (fun Q : κ[X] => Q.coeff j) h0
    simp only [hPl, finsetSum_coeff, Polynomial.coeff_monomial_apply, Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_single j (fun b _ hb => if_neg hb) (fun hn => absurd (Finset.mem_range.2 (by omega)) hn),
      if_pos rfl] at this
    exact this
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]

theorem eq_zero_of_forall_eval_map_eval_eq_zero [Infinite κ] (P : κ[X][X])
    (h : ∀ s t : κ, (P.map (evalRingHom t)).eval s = 0) : P = 0 := by
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_zero]
  refine Polynomial.funext fun t => ?_
  have h1 : P.map (evalRingHom t) = 0 := Polynomial.funext fun s => by simpa using h s t
  have := congrArg (fun Q : κ[X] => Q.coeff n) h1
  simpa [coeff_map] using this

theorem coeff_coeff_comp_X_add_C_X (p : A[X]) (n l : ℕ) :
    (((p.map C).comp (X + C X)).coeff n).coeff l = ((l + n).choose l : A) * p.coeff (l + n) := by
  have hm : hasseDeriv n (p.map C) = (hasseDeriv n p).map C := by
    apply Polynomial.ext
    intro m
    rw [hasseDeriv_coeff, coeff_map, coeff_map, hasseDeriv_coeff, map_mul, map_natCast]
  rw [← taylor_apply, taylor_coeff, hm, eval_map, eval₂_C_X, hasseDeriv_coeff, Nat.choose_symm_add]

end

end Desingularization.SemistableReduction.UniversalPolydiscs.UnipotentInvariants
