import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.UnramifiedResidueSeparable
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.ResidueVariableApproximation
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.EmbeddedLocalUniformizationDefs
open Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelSubrings
open Desingularization.SemistableReduction.PositiveCharUniformization Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.LocalizationAtCenter

theorem valuation_natCast_le_one {L : Type*} [Field L] (v : Valuation L ℝ≥0) (n : ℕ) : v (n : L) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact (v.map_add _ _).trans (max_le ih (by rw [map_one]))

theorem valuation_eval_lt_one_of_coeff_lt_one {L : Type*} [Field L] {v : Valuation L ℝ≥0} (D : L[X]) (g : L) (hg : v g ≤ 1)
    (hc : ∀ n, v (D.coeff n) < 1) : v (D.eval g) < 1 := by
  rw [eval_eq_sum_range]
  refine Valuation.map_sum_lt _ one_ne_zero fun n _ => ?_
  rw [map_mul, map_pow]
  exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hg)) (hc n)

theorem valuation_coeff_derivative_lt_one {L : Type*} [Field L] {v : Valuation L ℝ≥0} (D : L[X]) (hc : ∀ n, v (D.coeff n) < 1) :
    ∀ n, v ((derivative D).coeff n) < 1 := fun n => by
  rw [coeff_derivative, map_mul]
  have h1 := valuation_natCast_le_one v (n + 1)
  rw [Nat.cast_succ] at h1
  exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le h1) (hc (n + 1))

variable {C L : Type u} [Field C] [Field L] [Algebra C L] {vC : Valuation C ℝ≥0} {v : Valuation L ℝ≥0}

set_option maxHeartbeats 1600000 in
theorem exists_separable_polynomial_of_isEtaleSemistableChart {r c s : ℕ} {π : vC.integer} {R : Subalgebra vC.integer L}
    {x : Fin (r + 1) → L} {y : Fin c → L} {W : Fin s → L} (h : IsEtaleSemistableChart vC v π R x y W) :
    ∀ g ∈ R, ∃ G : (MvPolynomial (Fin s) vC.integer)[X],
      v ((G.map (MvPolynomial.aeval W).toRingHom).eval g) < 1 ∧
      v ((derivative (G.map (MvPolynomial.aeval W).toRingHom)).eval g) = 1 := by
  obtain ⟨-, -, ⟨E, f, hf, fx, fy, fW, hle, hR⟩, -, hx1, hy1, -, -⟩ := h
  have hRc : R = localizationAtCenter v E := SetLike.ext fun g => hR g
  subst hRc
  let _ : Algebra (SemistablePolynomialRing vC.integer r c s π) E := f.toRingHom.toAlgebra
  have hE : Algebra.Etale (SemistablePolynomialRing vC.integer r c s π) E := hf
  have hU : Algebra.IsUnramifiedAt (SemistablePolynomialRing vC.integer r c s π) (centerIdeal E hle) := inferInstance
  let φ' : SemistablePolynomialRing vC.integer r c s π →ₐ[vC.integer] L := E.val.comp f
  have hE1 : ∀ t, v (φ' t) ≤ 1 := fun t => hle _ (f t).2
  intro g hg
  obtain ⟨P, hP0, hP1⟩ := exists_separable_polynomial_of_isUnramifiedAt E hle φ'.toRingHom (fun _ => rfl) hU g hg
  have hJ : ∀ j ∈ Ideal.span (Set.range (SemistablePolynomialRing.semistableVar vC.integer r c s π) ∪ Set.range (SemistablePolynomialRing.smallVar vC.integer r c s π)),
      v (φ' j) < 1 := by
    intro j hj
    refine Submodule.span_induction (p := fun j _ => v (φ' j) < 1) ?_ ?_ ?_ ?_ hj
    · rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · have : φ' (SemistablePolynomialRing.semistableVar vC.integer r c s π i) = x i := fx i
        rw [this]; exact hx1 i
      · have : φ' (SemistablePolynomialRing.smallVar vC.integer r c s π j) = y j := fy j
        rw [this]; exact hy1 j
    · rw [map_zero, map_zero]; exact zero_lt_one
    · intro a b _ _ ha hb; rw [map_add]; exact Valuation.map_add_lt _ ha hb
    · intro t a _ ha; rw [smul_eq_mul, map_mul, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hE1 t)) ha
  have hσ : ∀ Q : MvPolynomial (Fin s) vC.integer,
      φ' (MvPolynomial.aeval (SemistablePolynomialRing.residueVar vC.integer r c s π) Q) = MvPolynomial.aeval W Q := by
    intro Q
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 2
    funext l; exact fW l
  choose Q hQ using exists_sub_aeval_residueVar_mem_span vC.integer r c s π
  let G : (MvPolynomial (Fin s) vC.integer)[X] :=
    ∑ n ∈ Finset.range (P.natDegree + 1), Polynomial.C (Q (P.coeff n)) * X ^ n
  set D := P.map φ'.toRingHom - G.map (MvPolynomial.aeval W).toRingHom with hD
  have hDc : ∀ n, v (D.coeff n) < 1 := by
    intro n
    rw [hD, coeff_sub, coeff_map, coeff_map]
    simp only [G, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq]
    split_ifs with hn
    · have e : φ'.toRingHom (P.coeff n) - (MvPolynomial.aeval W).toRingHom (Q (P.coeff n)) =
          φ' (P.coeff n - MvPolynomial.aeval (SemistablePolynomialRing.residueVar vC.integer r c s π) (Q (P.coeff n))) := by
        rw [map_sub, hσ]; rfl
      rw [e]; exact hJ _ (hQ _)
    · rw [Finset.mem_range, not_lt] at hn
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  have hg1 : v g ≤ 1 := valuation_le_one_of_mem_localizationAtCenter hle g hg
  refine ⟨G, ?_, ?_⟩
  · have e : (G.map (MvPolynomial.aeval W).toRingHom).eval g = (P.map φ'.toRingHom).eval g - D.eval g := by
      rw [hD, eval_sub]; ring
    rw [e]; exact Valuation.map_sub_lt _ hP0 (valuation_eval_lt_one_of_coeff_lt_one D g hg1 hDc)
  · have e : (derivative (G.map (MvPolynomial.aeval W).toRingHom)).eval g =
        (derivative (P.map φ'.toRingHom)).eval g + -(derivative D).eval g := by
      rw [hD, derivative_sub, eval_sub]; ring
    rw [e, Valuation.map_add_eq_of_lt_left, hP1]
    rw [Valuation.map_neg, hP1]; exact valuation_eval_lt_one_of_coeff_lt_one _ g hg1 (valuation_coeff_derivative_lt_one D hDc)

theorem chartResidueSeparable (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : ChartResidueSeparable k Ω w := by
  intro K r c s π R x y W h g hg
  exact exists_separable_polynomial_of_isEtaleSemistableChart h g hg

end Desingularization.SemistableReduction.LevelSubrings
