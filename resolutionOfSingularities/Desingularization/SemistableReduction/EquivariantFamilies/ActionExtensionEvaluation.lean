import Desingularization.MathlibCompat.RingHom
import Desingularization.SemistableReduction.EquivariantFamilies.ActionExtension
open IntermediateField MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.ActionExtension
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.HenselianFunctions.IsHenselianFunction Desingularization.SemistableReduction.EquivariantActions.ShiftAction

universe u
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

theorem evalPoint_restrictPoint_comp_map_integerInclusion (P : adjoinTuple K a →ₐ[k] Ω) {e : ℕ} (s : Fin e → Ω) :
    (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (Desingularization.restrict (normValuation Ω) (adjoinTuple K a)).integer) s).comp
        (MvPolynomial.map (integerInclusion (le_sup_left : K ≤ adjoinTuple K a))) =
      Desingularization.HenselianFunctions.evalPoint (restrictPoint (P.comp (inclusion (le_sup_left : K ≤ adjoinTuple K a))) (Desingularization.restrict (normValuation Ω) K).integer) s := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp only [RingHom.comp_apply, Desingularization.HenselianFunctions.evalPoint, map_C, coe_eval₂Hom, eval₂_C]
    rfl
  · simp [Desingularization.HenselianFunctions.evalPoint]

theorem extendAct_evalTupleInto_eq_mul_henselianFunction [CompleteSpace Ω] (hG : IsGaussTuple (normValuation Ω) K.val a 1) {e : ℕ}
    (ℓ : HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω e) (hℓ : IsClose ℓ) (p : MvPolynomial (Fin N) K)
    (hp : evalTupleInto (le_sup_left : K ≤ adjoinTuple K a) (apply_mem_adjoinTuple K a) p ≠ 0) :
    ∃ c : (Desingularization.restrict (normValuation Ω) (adjoinTuple K a)).integer, ‖integerToAmbient (adjoinTuple K a) c - 1‖ < 1 ∧
      ∃ g : (MvPolynomial (Fin e) (Desingularization.restrict (normValuation Ω) (adjoinTuple K a)).integer →+* Ω) → Ω,
      Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) (adjoinTuple K a)) (Desingularization.restrict (normValuation Ω) (adjoinTuple K a)).integer e) g (C c) ∧
      ∀ P s (h : IsPointOverValuation (Desingularization.restrict (normValuation Ω) (adjoinTuple K a)) P ∧ ∀ i, ‖s i‖ ≤ 1),
        extendAct hG ℓ hℓ P s (evalTupleInto le_sup_left (apply_mem_adjoinTuple K a) p) =
          P (evalTupleInto le_sup_left (apply_mem_adjoinTuple K a) p) *
            g (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (Desingularization.restrict (normValuation Ω) (adjoinTuple K a)).integer) s) := by
  classical
  choose c hc g hg hv using fun d => exists_act_eq_mul_henselianFunction_of_isClose ℓ hℓ (p.coeff d)
  have hip : ((evalTupleInto (le_sup_left : K ≤ adjoinTuple K a) (apply_mem_adjoinTuple K a) p : adjoinTuple K a) : Ω) ≠ 0 :=
    fun h => hp (Subtype.ext h)
  let m : (Fin N →₀ ℕ) → adjoinTuple K a := fun d =>
    evalTupleInto (le_sup_left : K ≤ adjoinTuple K a) (apply_mem_adjoinTuple K a) (monomial d (p.coeff d))
  have hm : ∀ d, ((m d : adjoinTuple K a) : Ω) = ((p.coeff d : K) : Ω) * ∏ i, a i ^ d i := fun d => by
    simp only [m, coe_evalTupleInto, eval₂_monomial, Finsupp.prod_pow]
    rfl
  have hpsum : evalTupleInto (le_sup_left : K ≤ adjoinTuple K a) (apply_mem_adjoinTuple K a) p = ∑ d ∈ p.support, m d := by
    conv_lhs => rw [p.as_sum]
    rw [RingHom.map_finsetSum]
  have hu1 : ∀ d, ‖((m d / evalTupleInto (le_sup_left : K ≤ adjoinTuple K a) (apply_mem_adjoinTuple K a) p : adjoinTuple K a) : Ω)‖ ≤ 1 :=
    fun d => by
      rw [IntermediateField.coe_div, norm_div, div_le_one (norm_pos_iff.2 hip), hm, norm_mul,
        coe_evalTupleInto]
      exact (norm_eq_and_norm_coeff_le_of_isGaussTuple hG).2 p d
  let uV : (Fin N →₀ ℕ) → (Desingularization.restrict (normValuation Ω) (adjoinTuple K a)).integer := fun d =>
    ⟨m d / evalTupleInto (le_sup_left : K ≤ adjoinTuple K a) (apply_mem_adjoinTuple K a) p, by
      change ‖((m d / evalTupleInto (le_sup_left : K ≤ adjoinTuple K a) (apply_mem_adjoinTuple K a) p : adjoinTuple K a) : Ω)‖₊ ≤ 1
      exact_mod_cast hu1 d⟩
  refine ⟨∑ d ∈ p.support, uV d * integerInclusion (le_sup_left : K ≤ adjoinTuple K a) (c d), ?_,
    fun π => ∑ d ∈ p.support, π (C (uV d)) *
      g d (π.comp (MvPolynomial.map (integerInclusion (le_sup_left : K ≤ adjoinTuple K a)))), ?_, ?_⟩
  · have hs : ∑ d ∈ p.support, ((m d : adjoinTuple K a) : Ω) /
        ((evalTupleInto (le_sup_left : K ≤ adjoinTuple K a) (apply_mem_adjoinTuple K a) p : adjoinTuple K a) : Ω) = 1 := by
      rw [← Finset.sum_div]
      have := map_sum (adjoinTuple K a).val m p.support
      rw [← hpsum] at this
      change _ / ((adjoinTuple K a).val _) = 1
      have hne : ∑ x ∈ p.support, (adjoinTuple K a).val (m x) ≠ 0 := by
        rw [← this]
        exact hip
      rw [this]
      exact div_self hne
    have e1 : integerToAmbient (adjoinTuple K a) (∑ d ∈ p.support, uV d * integerInclusion (le_sup_left : K ≤ adjoinTuple K a) (c d)) - 1 =
        ∑ d ∈ p.support, ((m d : adjoinTuple K a) : Ω) /
          ((evalTupleInto (le_sup_left : K ≤ adjoinTuple K a) (apply_mem_adjoinTuple K a) p : adjoinTuple K a) : Ω) *
            (((c d : K) : Ω) - 1) := by
      rw [RingHom.map_finsetSum]
      conv_lhs => rw [← hs]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [map_mul]
      change ((m d / _ : adjoinTuple K a) : Ω) * ((c d : K) : Ω) - _ = _
      rw [IntermediateField.coe_div]
      ring
    rw [e1]
    refine norm_sum_lt_of_forall_lt _ _ one_pos fun d _ => ?_
    rw [norm_mul, ← IntermediateField.coe_div]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hu1 d)).trans_lt (hc d)
  · have := isHenselianFunctionWithResidue_sum p.support (fun d π => π (C (uV d)) *
        g d (π.comp (MvPolynomial.map (integerInclusion (le_sup_left : K ≤ adjoinTuple K a)))))
      (fun d => C (uV d) * MvPolynomial.map (integerInclusion (le_sup_left : K ≤ adjoinTuple K a)) (C (c d)))
      (fun d _ => Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_mul (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply _) (isHenselianFunctionWithResidue_comp_map_integerInclusion (le_sup_left : K ≤ adjoinTuple K a) (hg d)))
    convert this using 1
    simp only [RingHom.map_finsetSum, map_mul, map_C]
  · intro P s h
    obtain ⟨h1, h2, -⟩ := extendAct_spec hG ℓ hℓ P s h
    have hPK : IsPointOverValuation (Desingularization.restrict (normValuation Ω) K) (P.comp (inclusion (le_sup_left : K ≤ adjoinTuple K a))) :=
      fun x => h.1 _
    have hψK : (extendAct hG ℓ hℓ P s).comp (inclusion (le_sup_left : K ≤ adjoinTuple K a)) =
        ℓ.act (P.comp (inclusion (le_sup_left : K ≤ adjoinTuple K a))) s := AlgHom.ext h1
    rw [apply_evalTupleInto, hψK]
    simp only [h2]
    rw [ShiftAction.eval₂_eq_sum_support, Finset.mul_sum, evalPoint_restrictPoint_comp_map_integerInclusion]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hv d _ s hPK h.2, evalPoint_C]
    have e2 : P (evalTupleInto (le_sup_left : K ≤ adjoinTuple K a) (apply_mem_adjoinTuple K a) p) * restrictPoint P _ (uV d) = P (m d) := by
      change _ * P (m d / _) = _
      rw [← map_mul, mul_div_cancel₀ _ hp]
    have e3 : P (m d) = (P.comp (inclusion (le_sup_left : K ≤ adjoinTuple K a))) (p.coeff d) *
        ∏ i, P ⟨a i, apply_mem_adjoinTuple K a i⟩ ^ d i := by
      simp only [m]
      rw [apply_evalTupleInto, eval₂_monomial, Finsupp.prod_pow]
      rfl
    rw [← mul_assoc, e2, e3]
    ring

end Desingularization.SemistableReduction.EquivariantActions.ActionExtension
