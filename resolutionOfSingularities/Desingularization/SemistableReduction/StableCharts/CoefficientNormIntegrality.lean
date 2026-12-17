import Desingularization.SemistableReduction.StableCharts.PointActionSeries
import Desingularization.SemistableReduction.EquivariantFamilies.SimpleRootPresentation
import Desingularization.SemistableReduction.EquivariantFamilies.PointActionIsometry
open IntermediateField Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace HenselianPresentation
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

noncomputable abbrev integerCoe (y : (Desingularization.restrict (normValuation Ω) L).integer) : Ω := ((y : L) : Ω)

theorem restrict_normValuation_apply (y : L) : Desingularization.restrict (normValuation Ω) L y = ‖(y : Ω)‖₊ := rfl

theorem mem_integer_of_norm_le_one {y : L} (h : ‖(y : Ω)‖ ≤ 1) : y ∈ (Desingularization.restrict (normValuation Ω) L).integer := by
  rw [Valuation.mem_integer_iff, restrict_normValuation_apply]
  exact_mod_cast h

theorem norm_coeff_le_evalPoint {sg : Fin 1 → Ω} (hG : IsGaussTuple (normValuation Ω) L.val sg 1)
    (p : MvPolynomial (Fin 1) (Desingularization.restrict (normValuation Ω) L).integer) (d : Fin 1 →₀ ℕ) :
    ‖integerCoe (p.coeff d)‖ ≤ ‖Desingularization.HenselianFunctions.evalPoint (restrictPoint L.val (Desingularization.restrict (normValuation Ω) L).integer) sg p‖ := by
  have h := hG.2 (MvPolynomial.map (Desingularization.restrict (normValuation Ω) L).integer.subtype p) d
  rw [MvPolynomial.coeff_map, MvPolynomial.eval₂_map] at h
  simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at h
  have h' : ‖L.val ((Desingularization.restrict (normValuation Ω) L).integer.subtype (p.coeff d))‖₊ ≤
      ‖MvPolynomial.eval₂ ((L.val : L →+* Ω).comp (Desingularization.restrict (normValuation Ω) L).integer.subtype) sg p‖₊ := h
  have e : Desingularization.HenselianFunctions.evalPoint (restrictPoint L.val (Desingularization.restrict (normValuation Ω) L).integer) sg p =
      MvPolynomial.eval₂ ((L.val : L →+* Ω).comp (Desingularization.restrict (normValuation Ω) L).integer.subtype) sg p := rfl
  rw [e]
  exact_mod_cast h'

theorem exists_eq_C_mul_of_norm_coeff_le (δ : (Desingularization.restrict (normValuation Ω) L).integer) (hδ : integerCoe δ ≠ 0)
    (p : MvPolynomial (Fin 1) (Desingularization.restrict (normValuation Ω) L).integer)
    (h : ∀ d, ‖integerCoe (p.coeff d)‖ ≤ ‖integerCoe δ‖) :
    ∃ q, p = MvPolynomial.C δ * q ∧
      ∀ d, ‖integerCoe (q.coeff d)‖ * ‖integerCoe δ‖ = ‖integerCoe (p.coeff d)‖ := by
  classical
  have hδL : δ.1 ≠ 0 := fun h0 => hδ (by simp [integerCoe, h0])
  have hmem : ∀ d, (p.coeff d).1 / δ.1 ∈ (Desingularization.restrict (normValuation Ω) L).integer := fun d => by
    apply mem_integer_of_norm_le_one
    rw [IntermediateField.coe_div, norm_div, div_le_one (norm_pos_iff.2 hδ)]
    exact h d
  let q : MvPolynomial (Fin 1) (Desingularization.restrict (normValuation Ω) L).integer :=
    ∑ d ∈ p.support, MvPolynomial.monomial d ⟨_, hmem d⟩
  have hq : ∀ d, q.coeff d = if d ∈ p.support then ⟨_, hmem d⟩ else 0 := by
    intro d
    simp only [q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
  refine ⟨q, ?_, fun d => ?_⟩
  · ext d
    rw [MvPolynomial.coeff_C_mul, hq]
    split_ifs with hd
    · have e : (δ * (⟨(p.coeff d).1 / δ.1, hmem d⟩ : (Desingularization.restrict (normValuation Ω) L).integer)) = p.coeff d :=
        Subtype.ext (by change δ.1 * ((p.coeff d).1 / δ.1) = (p.coeff d).1; field_simp)
      rw [e]
    · rw [mul_zero, MvPolynomial.notMem_support_iff.1 hd]
  · rw [hq]
    split_ifs with hd
    · change ‖(((p.coeff d).1 / δ.1 : L) : Ω)‖ * _ = _
      rw [IntermediateField.coe_div, norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hδ)]
    · rw [MvPolynomial.notMem_support_iff.1 hd]
      simp [integerCoe]

theorem mem_maximalIdealMvPolynomial_of_norm_coeff_lt_one (q : MvPolynomial (Fin 1) (Desingularization.restrict (normValuation Ω) L).integer) (h : ∀ d, ‖integerCoe (q.coeff d)‖ < 1) :
    q ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) L) (Desingularization.restrict (normValuation Ω) L).integer 1 := by
  rw [q.as_sum]
  refine Ideal.sum_mem _ fun d _ => ?_
  rw [show MvPolynomial.monomial d (q.coeff d) = MvPolynomial.C (q.coeff d) * MvPolynomial.monomial d 1 by
    rw [MvPolynomial.C_mul_monomial, mul_one]]
  refine Ideal.mul_mem_right _ _ (EquivariantActions.ActionExtension.C_mem_maximalIdealMvPolynomial _ ?_)
  rw [restrict_normValuation_apply]
  exact_mod_cast h d

theorem exists_eq_C_mul_of_dvd_coeff {R : Type*} [CommRing R] (H : Polynomial R) (c : R) (h : ∀ m, ∃ q, H.coeff m = c * q) :
    ∃ Pol : Polynomial R, H = Polynomial.C c * Pol := by
  classical
  choose q hq using h
  refine ⟨∑ m ∈ H.support, Polynomial.monomial m (q m), ?_⟩
  ext m
  rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · exact hq m
  · rw [Polynomial.notMem_support_iff.1 hm, mul_zero]

theorem norm_eval_sub_eval_le_of_norm_coeff_le_one (Q : Polynomial Ω) (hQ : ∀ n, ‖Q.coeff n‖ ≤ 1) {y y' : Ω} (hy : ‖y‖ ≤ 1) (hy' : ‖y'‖ ≤ 1) :
    ‖Q.eval y - Q.eval y'‖ ≤ ‖y - y'‖ := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun n _ => ?_
  rw [← mul_sub, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hQ n)).trans ?_
  rw [← Commute.geom_sum₂_mul (Commute.all y y') n, norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [norm_mul, norm_pow, norm_pow]
  exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hy) (by positivity) (pow_le_one₀ (norm_nonneg _) hy')

end HenselianPresentation
end Desingularization.SemistableReduction.FormalFlows
