import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.LocalizationUnitNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationUnitNorm
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {s : ℕ}

theorem exists_mvPolynomial_eval₂_eq_of_mem_adjoin (i : K →ₐ[k] K') (v : Fin s → K') (R₀ : Subalgebra vk.integer K) {x : K'}
    (hx : x ∈ Algebra.adjoin vk.integer (i '' (R₀ : Set K) ∪ Set.range v)) :
    ∃ P : MvPolynomial (Fin s) K, (∀ d, P.coeff d ∈ R₀) ∧ x = MvPolynomial.eval₂ (i : K →+* K') v P := by
  classical
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨r, hr, rfl⟩ | ⟨a, rfl⟩
    · refine ⟨MvPolynomial.C r, fun d => ?_, by rw [MvPolynomial.eval₂_C]; rfl⟩
      rw [MvPolynomial.coeff_C]; split_ifs
      · exact hr
      · exact R₀.zero_mem
    · refine ⟨MvPolynomial.X a, fun d => ?_, by rw [MvPolynomial.eval₂_X]⟩
      rw [MvPolynomial.coeff_X']; split_ifs
      · exact R₀.one_mem
      · exact R₀.zero_mem
  | algebraMap r =>
    refine ⟨MvPolynomial.C (algebraMap k K r), fun d => ?_, ?_⟩
    · rw [MvPolynomial.coeff_C]; split_ifs
      · exact R₀.algebraMap_mem r
      · exact R₀.zero_mem
    · rw [MvPolynomial.eval₂_C]; exact (i.commutes r).symm
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P + Q, fun d => by rw [MvPolynomial.coeff_add_apply]; exact R₀.add_mem (hP d) (hQ d),
      by rw [MvPolynomial.eval₂_add]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P * Q, fun d => by
      rw [MvPolynomial.coeff_mul]; exact R₀.sum_mem fun p _ => R₀.mul_mem (hP _) (hQ _),
      by rw [MvPolynomial.eval₂_mul]⟩

section
variable {w : SeminormPoint vk K'} (hw : w.R = ⊤)
include hw

theorem toFun_prod {α : Type*} (t : Finset α) (g : α → K') : w.v (∏ a ∈ t, g a) = ∏ a ∈ t, w.v (g a) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, w.one]
  | insert a t ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, toFun_mul hw, ih]
end

variable {η : SeminormPoint vk K} {η' : SeminormPoint vk K'} {i : K →ₐ[k] K'} {v : Fin s → K'} {c : Fin s → ℝ}

theorem toFun_eval₂_le_of_coeff_le (hg : IsGaussExtension i v c η η') (hR' : η'.R = ⊤) (hc0 : ∀ a, 0 ≤ c a)
    (P : MvPolynomial (Fin s) K) (t : ℝ) (ht : 0 ≤ t) (h : ∀ d, η.v (P.coeff d) * radiusPow c d ≤ t) :
    η'.v (MvPolynomial.eval₂ (i : K →+* K') v P) ≤ t := by
  rw [MvPolynomial.eval₂_eq]
  refine toFun_sum_le hR' _ _ t ht fun d _ => ?_
  rw [toFun_mul hR', toFun_prod hR']
  have e1 : η'.v ((i : K →+* K') (P.coeff d)) = η.v (P.coeff d) := (hg.1.2 _).symm
  have e2 : ∏ a ∈ d.support, η'.v (v a ^ d a) = radiusPow c d := by
    unfold radiusPow Finsupp.prod
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [toFun_pow hR', hg.2.2.1]
  rw [e1, e2]; exact h d

theorem radiusPow_nonneg (hc0 : ∀ a, 0 ≤ c a) (d : Fin s →₀ ℕ) : 0 ≤ radiusPow c d :=
  Finset.prod_nonneg fun a _ => pow_nonneg (hc0 a) _

theorem radiusPow_le_one (hc0 : ∀ a, 0 ≤ c a) (hc1 : ∀ a, c a ≤ 1) (d : Fin s →₀ ℕ) : radiusPow c d ≤ 1 :=
  Finset.prod_le_one₀ (fun a _ => pow_nonneg (hc0 a) _) fun a _ => pow_le_one₀ (hc0 a) (hc1 a)

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationUnitNorm
