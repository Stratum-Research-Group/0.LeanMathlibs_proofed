import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.RationalSpecialization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldToricCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace InvariantField
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ApproximableElements
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem hasCoeffsIn_sum {A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω} {ι : Type*} (s : Finset ι) (f : ι → Polynomial Ω)
    (h : ∀ i ∈ s, HasCoeffsIn A (f i)) : HasCoeffsIn A (∑ i ∈ s, f i) := fun m => by
  rw [finsetSum_coeff]
  exact sum_mem fun i hi => h i hi m

theorem hasCoeffsIn_pow {A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω} {p : Polynomial Ω} (hp : HasCoeffsIn A p) (n : ℕ) :
    HasCoeffsIn A (p ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact hasCoeffsIn_one
  | succ n ih =>
    rw [pow_succ]
    exact hasCoeffsIn_mul ih hp

theorem comp_eq_sum_coeff_mul_pow (p q : Polynomial Ω) :
    p.comp q = ∑ i ∈ Finset.range (p.natDegree + 1), C (p.coeff i) * q ^ i := by
  rw [comp, eval₂_eq_sum_range]

theorem hasCoeffsIn_comp {A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω} {p q : Polynomial Ω} (hp : HasCoeffsIn A p)
    (hq : HasCoeffsIn A q) : HasCoeffsIn A (p.comp q) := by
  rw [comp_eq_sum_coeff_mul_pow]
  exact hasCoeffsIn_sum _ _ fun i _ => hasCoeffsIn_mul (hasCoeffsIn_C (hp i)) (hasCoeffsIn_pow hq i)

def integerSubalgebra (hw : ValuationCharts.GroundFields.IsGround k Ω w) : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω where
  carrier := {x | w x ≤ 1}
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, map_mul] at *
    calc w x * w y ≤ 1 * 1 := mul_le_mul' hx hy
      _ = 1 := one_mul 1
  add_mem' {x y} hx hy := show w (x + y) ≤ 1 from (Valuation.map_add _ _ _).trans (max_le hx hy)
  algebraMap_mem' c := (Valuation.mem_integer_iff _ _).1 c.2

theorem valuation_coeff_le_eval_of_isGaussTuple {L : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} (hG : IsGaussTuple w L.val a 1) (l : Fin N)
    (P : Polynomial Ω) (hP : ∀ m, P.coeff m ∈ L) (m : ℕ) : w (P.coeff m) ≤ w (P.eval (a l)) := by
  classical
  set n := P.natDegree
  by_cases hm : n < m
  · rw [P.coeff_eq_zero_of_natDegree_lt hm, map_zero]
    exact bot_le
  push Not at hm
  set Q : MvPolynomial (Fin N) L :=
    ∑ e ∈ Finset.range (n + 1), MvPolynomial.monomial (Finsupp.single l e) ⟨P.coeff e, hP e⟩ with hQ
  have hc : Q.coeff (Finsupp.single l m) = ⟨P.coeff m, hP m⟩ := by
    rw [hQ, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (Finsupp.single_injective l h)
    · intro h
      exact absurd (Finset.mem_range.2 (by omega)) h
  have he : MvPolynomial.eval₂ (L.val : L →+* Ω) a Q = P.eval (a l) := by
    rw [hQ, MvPolynomial.eval₂_sum, eval_eq_sum_range]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [MvPolynomial.eval₂_monomial, Finsupp.prod_single_index (by simp)]
    rfl
  have h := hG.2 Q (Finsupp.single l m)
  rw [hc, he] at h
  simpa using h

theorem coeff_mul_pow_le_eval_of_apply_eq_mul_one_add (hw : ValuationCharts.GroundFields.IsGround k Ω w) {L F : IntermediateField k Ω} {N : ℕ}
    {a : Fin N → Ω} (hG : IsGaussTuple w L.val a 1) (l : Fin N) (g : Ω ≃ₐ[k] Ω) (hg : ∀ z, w (g z) = w z)
    (hF : F ≤ L) (hfix : ∀ y ∈ F, g y = y) {t : Ω} (htL : t ∈ L) (hgt : g t = t * (1 + a l))
    (G : Polynomial Ω) (hCoeffMem : ∀ e, G.coeff e ∈ F) (e : ℕ) : w (G.coeff e) * w t ^ e ≤ w (G.eval t) := by
  classical
  set n := G.natDegree
  by_cases he : n < e
  · rw [G.coeff_eq_zero_of_natDegree_lt he, map_zero, zero_mul]
    exact bot_le
  push Not at he
  set G' : Polynomial Ω := ∑ i ∈ Finset.range (n + 1), monomial i (G.coeff i * t ^ i) with hG'
  have hG'c : ∀ i, G'.coeff i = if i ∈ Finset.range (n + 1) then G.coeff i * t ^ i else 0 := by
    intro i
    rw [hG', finsetSum_coeff]
    simp only [Polynomial.coeff_monomial_apply]
    rw [Finset.sum_ite_eq']
  have hG'L : HasCoeffsIn (L.toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w)) G' := fun i => by
    rw [hG'c]
    split_ifs
    · exact mul_mem (hF (hCoeffMem i)) (pow_mem htL i)
    · exact zero_mem _
  have hG'e : ∀ u, G'.eval u = G.eval (t * u) := by
    intro u
    rw [hG', eval_finsetSum, eval_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_monomial, mul_pow]
    ring
  set H := G'.comp (X + C 1) with hH
  have hCoeffsIn : HasCoeffsIn (L.toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w)) H :=
    hasCoeffsIn_comp hG'L
      (hasCoeffsIn_add hasCoeffsIn_X (hasCoeffsIn_C (L.toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w)).one_mem))
  have hinv : G' = H.comp (X - C 1) := by
    rw [hH, comp_assoc]
    simp
  have hcoef : G'.coeff e = ∑ m ∈ Finset.range (H.natDegree + 1),
      H.coeff m * ((X - C (1 : Ω)) ^ m : Polynomial Ω).coeff e := by
    conv_lhs => rw [hinv, comp_eq_sum_coeff_mul_pow]
    rw [finsetSum_coeff]
    simp only [coeff_C_mul]
  have hint : ∀ m, HasCoeffsIn (integerSubalgebra hw) ((X - C (1 : Ω)) ^ m) := fun m =>
    hasCoeffsIn_pow (hasCoeffsIn_sub hasCoeffsIn_X (hasCoeffsIn_C ((integerSubalgebra hw).one_mem))) m
  have hHe : H.eval (a l) = g (G.eval t) := by
    rw [hH, eval_comp, eval_add, eval_X, eval_C, hG'e]
    have : g (G.eval t) = G.eval (g t) := by
      rw [eval_eq_sum_range, eval_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, hfix _ (hCoeffMem i)]
    rw [this, hgt]
    ring_nf
  have hle : w (G'.coeff e) ≤ w (H.eval (a l)) := by
    rw [hcoef]
    refine Valuation.map_sum_le _ fun m _ => ?_
    rw [map_mul]
    calc w (H.coeff m) * w (((X - C (1 : Ω)) ^ m : Polynomial Ω).coeff e) ≤ w (H.coeff m) * 1 :=
          mul_le_mul_of_nonneg_left (hint m e) bot_le
      _ = w (H.coeff m) := mul_one _
      _ ≤ _ := valuation_coeff_le_eval_of_isGaussTuple hG l H hCoeffsIn m
  rw [hHe, hg, hG'c, if_pos (Finset.mem_range.2 (by omega)), map_mul, map_pow] at hle
  exact hle

end InvariantField
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
