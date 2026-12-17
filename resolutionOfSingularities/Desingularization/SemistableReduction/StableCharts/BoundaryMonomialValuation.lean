import Desingularization.SemistableReduction.StableCharts.UnitBallPrescribedValuation
open scoped NNReal
open MvPolynomial Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts
universe u
namespace Desingularization.SemistableReduction.FormalFlows.UnitBallMonomials

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

theorem valuation_evalMonomial_boundaryParam (C : MonomialChart w K) (α : Fin C.r → ℕ) :
    w ((evalMonomial (boundaryParam C) α : C.R) : Ω) = ∏ i, w (C.x i) ^ α i := by
  rw [coe_evalMonomial, evalMonomial, map_prod]; simp [boundaryParam]

theorem eq_of_valuation_evalMonomial_eq (C : MonomialChart w K) (a b : Fin C.r → ℕ)
    (h : w ((evalMonomial (boundaryParam C) a : C.R) : Ω) = w ((evalMonomial (boundaryParam C) b : C.R) : Ω)) : a = b := by
  rw [valuation_evalMonomial_boundaryParam, valuation_evalMonomial_boundaryParam] at h
  have hne : ∀ i, w (C.x i) ≠ 0 := fun i => (w.ne_zero_iff).2 (monomialCoordinates_ne_zero C i)
  have h1 : ∏ i, w (C.x i) ^ ((a i : ℤ) - (b i : ℤ)) = 1 := by
    simp_rw [zpow_sub₀ (hne _), zpow_natCast, Finset.prod_div_distrib, h]
    exact div_self (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hne i))
  have := C.valIndep.2 _ h1
  funext i
  have := congrFun this i
  simp only [Pi.zero_apply, sub_eq_zero, Nat.cast_inj] at this
  exact this

theorem exists_eq_mul_evalMonomial_add_listEval_boundaryParam (C : MonomialChart w K) (g : C.R) : ∃ (α₀ : Fin C.r → ℕ) (h : C.R) (L : List ((Fin C.r → ℕ) × C.R)),
    ((g : Ω) ≠ 0 → h ∉ Ideal.span (Set.range (boundaryParam C)) ∧
      (∀ p ∈ L, w ((evalMonomial (boundaryParam C) p.1 : C.R) : Ω) < w ((evalMonomial (boundaryParam C) α₀ : C.R) : Ω)) ∧
      g = h * evalMonomial (boundaryParam C) α₀ + listEval L (boundaryParam C)) := by
  by_cases hg : (g : Ω) = 0
  · exact ⟨0, 0, [], fun h => absurd hg h⟩
  · obtain ⟨α₀, h, L, h1, h2, h3⟩ := exists_eq_mul_evalMonomial_add_listEval w (valuation_le_one C) (boundaryParam C) (monomialCoordinates_ne_zero C) (fun i => (C.x_mem i).2)
      (eq_of_valuation_evalMonomial_eq C) g hg
    exact ⟨α₀, h, L, fun _ => ⟨h1, h2, h3⟩⟩

theorem apply_evalMonomial_boundaryParam (C : MonomialChart w K) (Q : C.R →ₐ[k] Ω) (hQx : ∀ i, Q (boundaryParam C i) = C.x i) (α : Fin C.r → ℕ) :
    Q (evalMonomial (boundaryParam C) α) = ((evalMonomial (boundaryParam C) α : C.R) : Ω) := by
  have := coe_evalMonomial (boundaryParam C) α
  unfold evalMonomial at this ⊢
  rw [map_prod]; simp_rw [map_pow, hQx]; rw [this]; rfl

theorem valuation_apply_listEval_le (C : MonomialChart w K) (Q : C.R →ₐ[k] Ω) (hQ : ∀ f, w (Q f - f) < 1)
    (hQx : ∀ i, Q (boundaryParam C i) = C.x i) :
    ∀ L : List ((Fin C.r → ℕ) × C.R), w (Q (listEval L (boundaryParam C))) ≤ listMaxNorm w L (boundaryParam C)
  | [] => by simp [listEval, listMaxNorm]
  | q :: L => by
    have ih := valuation_apply_listEval_le C Q hQ hQx L
    simp only [listEval, listMaxNorm, List.map_cons, List.foldr_cons, List.sum_cons] at ih ⊢
    rw [map_add]
    refine (w.map_add _ _).trans (max_le_max ?_ ih)
    rw [map_mul, map_mul, apply_evalMonomial_boundaryParam C Q hQx]
    exact mul_le_of_le_one_left' (valuation_apply_le_one_of_close C Q hQ _)

theorem valuation_apply_mul_evalMonomial_add_listEval (C : MonomialChart w K) (Q : C.R →ₐ[k] Ω) (hQ : ∀ f, w (Q f - f) < 1)
    (hQx : ∀ i, Q (boundaryParam C i) = C.x i) (α₀ : Fin C.r → ℕ) (h : C.R) (L : List ((Fin C.r → ℕ) × C.R))
    (hlt : listMaxNorm w L (boundaryParam C) < w (Q h) * w ((evalMonomial (boundaryParam C) α₀ : C.R) : Ω)) :
    w (Q (h * evalMonomial (boundaryParam C) α₀ + listEval L (boundaryParam C))) = w (Q h) * w ((evalMonomial (boundaryParam C) α₀ : C.R) : Ω) := by
  rw [map_add, add_comm, w.map_add_eq_of_lt_right, map_mul, map_mul, apply_evalMonomial_boundaryParam C Q hQx]
  rw [map_mul, apply_evalMonomial_boundaryParam C Q hQx]
  exact lt_of_le_of_lt (valuation_apply_listEval_le C Q hQ hQx L) (by rwa [map_mul])

theorem exists_valuation_lt_one_and_lt_pow [IsAlgClosed Ω] {z : Ω} (hz0 : 0 < w z) (hz1 : w z < 1) {M₀ : ℝ≥0} (hM : M₀ < 1) {d : ℕ}
    (hd : 0 < d) : ∃ τ : Ω, w τ < 1 ∧ M₀ < w τ ^ d := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hz0 hM
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_pow_nat_eq z (n := (n + 1) * d) (by positivity)
  have e : (w τ ^ d) ^ (n + 1) = w z := by rw [← pow_mul, mul_comm, ← map_pow, hτ]
  refine ⟨τ, ?_, ?_⟩
  · by_contra hge
    push Not at hge
    have : 1 ≤ (w τ ^ d) ^ (n + 1) := one_le_pow₀ (one_le_pow₀ hge)
    rw [e] at this; exact absurd hz1 (not_lt.2 this)
  · refine lt_of_pow_lt_pow_left₀ (n + 1) zero_le ?_
    rw [e]
    exact lt_of_le_of_lt (pow_le_pow_of_le_one zero_le hM.le (Nat.le_succ n)) hn

end Desingularization.SemistableReduction.FormalFlows.UnitBallMonomials
