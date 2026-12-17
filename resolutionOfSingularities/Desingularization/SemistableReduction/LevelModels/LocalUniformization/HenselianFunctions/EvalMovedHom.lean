import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallNormStability
namespace FamilyConjugation
namespace AdditiveSystemSolutions
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.BallPointCompatibility
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {N : ℕ} {a : Fin N → Ω} {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω}

theorem norm_prod_sub_prod_lt_one {ι : Type*} (s : Finset ι) (x y : ι → Ω) (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    (hxy : ∀ i, ‖x i - y i‖ < 1) : ‖∏ i ∈ s, x i - ∏ i ∈ s, y i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have e : x j * ∏ i ∈ s, x i - y j * ∏ i ∈ s, y i =
        x j * (∏ i ∈ s, x i - ∏ i ∈ s, y i) + (x j - y j) * ∏ i ∈ s, y i := by ring
    rw [e]
    have hpy : ‖∏ i ∈ s, y i‖ ≤ 1 := by
      rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hy i
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul]
      calc ‖x j‖ * ‖∏ i ∈ s, x i - ∏ i ∈ s, y i‖ ≤ 1 * ‖∏ i ∈ s, x i - ∏ i ∈ s, y i‖ :=
            mul_le_mul_of_nonneg_right (hx j) (norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact ih
    · rw [norm_mul]
      calc ‖x j - y j‖ * ‖∏ i ∈ s, y i‖ ≤ ‖x j - y j‖ * 1 :=
            mul_le_mul_of_nonneg_left hpy (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact hxy j

theorem norm_pow_sub_pow_lt_one (x y : Ω) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hxy : ‖x - y‖ < 1) (n : ℕ) :
    ‖x ^ n - y ^ n‖ < 1 := by
  have h := norm_prod_sub_prod_lt_one (Finset.range n) (fun _ => x) (fun _ => y) (fun _ => hx) (fun _ => hy)
    (fun _ => hxy)
  simpa using h

theorem norm_evalMovedHom_sub_evalAlgHom_lt_one (ha1 : ∀ i, ‖a i‖ = 1) (hB1 : ∀ f ∈ B, ‖f‖ ≤ 1) (φ : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω)
    (hφ : ∀ f : B, ‖φ f - f‖ < 1) (α : Fin N → Ω) (hα : ∀ i, ‖α i - a i‖ < 1)
    (p : MvPolynomial (Fin N) B) : ‖evalMovedHom φ α p - evalAlgHom B a p‖ < 1 := by
  have hα1 : ∀ i, ‖α i‖ = 1 := fun i => by
    rw [← ha1 i]; exact norm_eq_of_norm_sub_lt (by rw [ha1]; exact hα i)
  rw [evalMovedHom_eq_sum, evalAlgHom_eq_sum, ← Finset.sum_sub_distrib]
  refine norm_sum_lt_of_forall_lt _ _ one_pos fun d _ => ?_
  have e : φ (p.coeff d) * ∏ i ∈ d.support, α i ^ d i
        - ((p.coeff d : B) : Ω) * ∏ i ∈ d.support, a i ^ d i =
      (φ (p.coeff d) - ((p.coeff d : B) : Ω)) * ∏ i ∈ d.support, α i ^ d i +
        ((p.coeff d : B) : Ω) * (∏ i ∈ d.support, α i ^ d i - ∏ i ∈ d.support, a i ^ d i) := by
    ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
  · rw [norm_mul, norm_prod_pow_eq_one hα1, mul_one]; exact hφ _
  · rw [norm_mul]
    have hc := hB1 _ (p.coeff d).2
    have hd : ‖∏ i ∈ d.support, α i ^ d i - ∏ i ∈ d.support, a i ^ d i‖ < 1 :=
      norm_prod_sub_prod_lt_one _ (fun i => α i ^ d i) (fun i => a i ^ d i)
        (fun i => by rw [norm_pow, hα1, one_pow]) (fun i => by rw [norm_pow, ha1, one_pow])
        (fun i => norm_pow_sub_pow_lt_one _ _ (hα1 i).le (ha1 i).le (hα i) _)
    calc ‖((p.coeff d : B) : Ω)‖ * ‖∏ i ∈ d.support, α i ^ d i - ∏ i ∈ d.support, a i ^ d i‖ ≤
          1 * ‖∏ i ∈ d.support, α i ^ d i - ∏ i ∈ d.support, a i ^ d i‖ :=
          mul_le_mul_of_nonneg_right hc (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hd

theorem norm_evalMovedHom_eq_one (ha1 : ∀ i, ‖a i‖ = 1) (hB1 : ∀ f ∈ B, ‖f‖ ≤ 1) (φ : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω)
    (hφ : ∀ f : B, ‖φ f - f‖ < 1) (α : Fin N → Ω) (hα : ∀ i, ‖α i - a i‖ < 1)
    {p : MvPolynomial (Fin N) B} (h : ‖evalAlgHom B a p‖ = 1) : ‖evalMovedHom φ α p‖ = 1 := by
  rw [← h]; exact norm_eq_of_norm_sub_lt (by rw [h]; exact norm_evalMovedHom_sub_evalAlgHom_lt_one ha1 hB1 φ hφ α hα p)

theorem evalMovedHom_div_eq_of_evalAlgHom_div_eq {L : IntermediateField k Ω} (hBL : ∀ f ∈ B, f ∈ L) (hB1 : ∀ f ∈ B, ‖f‖ ≤ 1)
    (hG : IsGaussTuple (normValuation Ω) L.val a 1) (φ : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hφ : ∀ f : B, ‖φ f - f‖ < 1)
    (α : Fin N → Ω)
    (hα : ∀ i, ‖α i - a i‖ < 1) {pg ph pg' ph' : MvPolynomial (Fin N) B}
    (hh : ‖evalAlgHom B a ph‖ = 1) (hh' : ‖evalAlgHom B a ph'‖ = 1)
    (he : evalAlgHom B a pg / evalAlgHom B a ph = evalAlgHom B a pg' / evalAlgHom B a ph') :
    evalMovedHom φ α pg / evalMovedHom φ α ph = evalMovedHom φ α pg' / evalMovedHom φ α ph' := by
  have ha1 := norm_eq_one_of_isGaussTuple hG
  have h0 : evalAlgHom B a ph ≠ 0 := fun h => by rw [h, norm_zero] at hh; exact zero_ne_one hh
  have h0' : evalAlgHom B a ph' ≠ 0 := fun h => by rw [h, norm_zero] at hh'; exact zero_ne_one hh'
  have q0 : evalMovedHom φ α ph ≠ 0 := fun h => by
    have h1 := norm_evalMovedHom_eq_one ha1 hB1 φ hφ α hα hh
    rw [h, norm_zero] at h1; exact zero_ne_one h1
  have q0' : evalMovedHom φ α ph' ≠ 0 := fun h => by
    have h1 := norm_evalMovedHom_eq_one ha1 hB1 φ hφ α hα hh'
    rw [h, norm_zero] at h1; exact zero_ne_one h1
  rw [div_eq_div_iff h0 h0'] at he
  rw [div_eq_div_iff q0 q0']
  have hp : pg * ph' = pg' * ph := evalAlgHom_injective_of_isGaussTuple hBL hG (by rw [map_mul, map_mul, he])
  rw [← map_mul, ← map_mul, hp]

end
end AdditiveSystemSolutions
end FamilyConjugation
end BallNormStability
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
