import Desingularization.MathlibCompat.RingHom
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ExtendedAction
open IntermediateField MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ExtendedAction
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction

universe u
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

theorem evalPoint_comp_map_valuationRingInclusion (P : adjoinParams K a →ₐ[k] Ω) {e : ℕ} (s : Fin e → Ω) :
    (evalPoint (restrictPoint P (restrictValuation (normValuation Ω) (adjoinParams K a)).integer) s).comp
        (MvPolynomial.map (valuationRingInclusion (le_sup_left : K ≤ adjoinParams K a))) =
      evalPoint (restrictPoint (P.comp (inclusion (le_sup_left : K ≤ adjoinParams K a))) (restrictValuation (normValuation Ω) K).integer) s := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp only [RingHom.comp_apply, evalPoint, map_C, coe_eval₂Hom, eval₂_C]; rfl
  · simp [evalPoint]

theorem exists_extendedAct_evalTupleHom_eq_mul [CompleteSpace Ω] (hG : IsGaussTuple (normValuation Ω) K.val a 1) {e : ℕ}
    (ℓ : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e) (hℓ : ActsCloseToIdentity ℓ) (p : MvPolynomial (Fin N) K)
    (hp : evalTupleHom (le_sup_left : K ≤ adjoinParams K a) (mem_adjoinParams K a) p ≠ 0) :
    ∃ c : (restrictValuation (normValuation Ω) (adjoinParams K a)).integer, ‖valuationRingToField (adjoinParams K a) c - 1‖ < 1 ∧
      ∃ g : (MvPolynomial (Fin e) (restrictValuation (normValuation Ω) (adjoinParams K a)).integer →+* Ω) → Ω,
      IsHenselianFunctionWithResidue (extendedMaximalIdeal (restrictValuation (normValuation Ω) (adjoinParams K a)) (restrictValuation (normValuation Ω) (adjoinParams K a)).integer e) g (C c) ∧
      ∀ P s (h : IsIsometricPoint (restrictValuation (normValuation Ω) (adjoinParams K a)) P ∧ ∀ i, ‖s i‖ ≤ 1),
        extendedAct hG ℓ hℓ P s (evalTupleHom le_sup_left (mem_adjoinParams K a) p) =
          P (evalTupleHom le_sup_left (mem_adjoinParams K a) p) *
            g (evalPoint (restrictPoint P (restrictValuation (normValuation Ω) (adjoinParams K a)).integer) s) := by
  classical
  choose c hc g hg hv using fun d => exists_act_eq_mul_of_actsCloseToIdentity ℓ hℓ (p.coeff d)
  have hip : ((evalTupleHom (le_sup_left : K ≤ adjoinParams K a) (mem_adjoinParams K a) p : adjoinParams K a) : Ω) ≠ 0 :=
    fun h => hp (Subtype.ext h)
  let m : (Fin N →₀ ℕ) → adjoinParams K a := fun d =>
    evalTupleHom (le_sup_left : K ≤ adjoinParams K a) (mem_adjoinParams K a) (monomial d (p.coeff d))
  have hm : ∀ d, ((m d : adjoinParams K a) : Ω) = ((p.coeff d : K) : Ω) * ∏ i, a i ^ d i := fun d => by
    simp only [m, coe_evalTupleHom, eval₂_monomial, Finsupp.prod_pow]; rfl
  have hpsum : evalTupleHom (le_sup_left : K ≤ adjoinParams K a) (mem_adjoinParams K a) p = ∑ d ∈ p.support, m d := by
    conv_lhs => rw [p.as_sum]
    rw [RingHom.map_finsetSum]
  have hu1 : ∀ d, ‖((m d / evalTupleHom (le_sup_left : K ≤ adjoinParams K a) (mem_adjoinParams K a) p : adjoinParams K a) : Ω)‖ ≤ 1 :=
    fun d => by
      rw [IntermediateField.coe_div, norm_div, div_le_one (norm_pos_iff.2 hip), hm, norm_mul,
        coe_evalTupleHom]
      exact (norm_le_norm_eval₂_of_isGaussTuple hG).2 p d
  let uV : (Fin N →₀ ℕ) → (restrictValuation (normValuation Ω) (adjoinParams K a)).integer := fun d =>
    ⟨m d / evalTupleHom (le_sup_left : K ≤ adjoinParams K a) (mem_adjoinParams K a) p, by
      change ‖((m d / evalTupleHom (le_sup_left : K ≤ adjoinParams K a) (mem_adjoinParams K a) p : adjoinParams K a) : Ω)‖₊ ≤ 1
      exact_mod_cast hu1 d⟩
  refine ⟨∑ d ∈ p.support, uV d * valuationRingInclusion (le_sup_left : K ≤ adjoinParams K a) (c d), ?_,
    fun π => ∑ d ∈ p.support, π (C (uV d)) *
      g d (π.comp (MvPolynomial.map (valuationRingInclusion (le_sup_left : K ≤ adjoinParams K a)))), ?_, ?_⟩
  · have hs : ∑ d ∈ p.support, ((m d : adjoinParams K a) : Ω) /
        ((evalTupleHom (le_sup_left : K ≤ adjoinParams K a) (mem_adjoinParams K a) p : adjoinParams K a) : Ω) = 1 := by
      rw [← Finset.sum_div]
      have := map_sum (adjoinParams K a).val m p.support
      rw [← hpsum] at this
      change _ / ((adjoinParams K a).val _) = 1
      have hne : ∑ x ∈ p.support, (adjoinParams K a).val (m x) ≠ 0 := by rw [← this]; exact hip
      rw [this]; exact div_self hne
    have e1 : valuationRingToField (adjoinParams K a) (∑ d ∈ p.support, uV d * valuationRingInclusion (le_sup_left : K ≤ adjoinParams K a) (c d)) - 1 =
        ∑ d ∈ p.support, ((m d : adjoinParams K a) : Ω) /
          ((evalTupleHom (le_sup_left : K ≤ adjoinParams K a) (mem_adjoinParams K a) p : adjoinParams K a) : Ω) * (((c d : K) : Ω) - 1) := by
      rw [RingHom.map_finsetSum]
      conv_lhs => rw [← hs]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [map_mul]
      change ((m d / _ : adjoinParams K a) : Ω) * ((c d : K) : Ω) - _ = _
      rw [IntermediateField.coe_div]; ring
    rw [e1]
    refine norm_sum_lt _ _ one_pos fun d _ => ?_
    rw [norm_mul, ← IntermediateField.coe_div]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hu1 d)).trans_lt (hc d)
  · have := isHenselianFunctionWithResidue_sum p.support (fun d π => π (C (uV d)) *
        g d (π.comp (MvPolynomial.map (valuationRingInclusion (le_sup_left : K ≤ adjoinParams K a)))))
      (fun d => C (uV d) * MvPolynomial.map (valuationRingInclusion (le_sup_left : K ≤ adjoinParams K a)) (C (c d)))
      (fun d _ => isHenselianFunctionWithResidue_mul (isHenselianFunctionWithResidue_apply _) (isHenselianFunctionWithResidue_map_valuationRingInclusion (le_sup_left : K ≤ adjoinParams K a) (hg d)))
    convert this using 1
    simp only [RingHom.map_finsetSum, map_mul, map_C]
  · intro P s h
    obtain ⟨h1, h2, -⟩ := extendedAct_spec hG ℓ hℓ P s h
    have hPK : IsIsometricPoint (restrictValuation (normValuation Ω) K) (P.comp (inclusion (le_sup_left : K ≤ adjoinParams K a))) :=
      fun x => h.1 _
    have hψK : (extendedAct hG ℓ hℓ P s).comp (inclusion (le_sup_left : K ≤ adjoinParams K a)) =
        ℓ.act (P.comp (inclusion (le_sup_left : K ≤ adjoinParams K a))) s := AlgHom.ext h1
    rw [apply_evalTupleHom, hψK]
    simp only [h2]
    rw [StartingAction.eval₂_eq_sum_support, Finset.mul_sum, evalPoint_comp_map_valuationRingInclusion]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hv d _ s hPK h.2, evalPoint_C]
    have e2 : P (evalTupleHom (le_sup_left : K ≤ adjoinParams K a) (mem_adjoinParams K a) p) * restrictPoint P _ (uV d) = P (m d) := by
      change _ * P (m d / _) = _
      rw [← map_mul, mul_div_cancel₀ _ hp]
    have e3 : P (m d) = (P.comp (inclusion (le_sup_left : K ≤ adjoinParams K a))) (p.coeff d) *
        ∏ i, P ⟨a i, mem_adjoinParams K a i⟩ ^ d i := by
      simp only [m]
      rw [apply_evalTupleHom, eval₂_monomial, Finsupp.prod_pow]; rfl
    rw [← mul_assoc, e2, e3]; ring

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ExtendedAction
