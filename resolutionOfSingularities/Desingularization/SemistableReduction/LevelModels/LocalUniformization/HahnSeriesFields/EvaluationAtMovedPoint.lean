import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HenselianFunctionsAndShiftedPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleAlgebraicIndependence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.BallPointCompatibility
namespace ChartExtension
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {N : ℕ}

theorem norm_evalMovedHom_lt_one {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} {a : Fin N → Ω} (ha : ∀ i, ‖a i‖ ≤ 1) (φ : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω)
    (p : MvPolynomial (Fin N) B) (h : ∀ d, ‖φ (p.coeff d)‖ < 1) : ‖evalMovedHom φ a p‖ < 1 := by
  rw [evalMovedHom_eq_sum]
  refine norm_sum_lt_of_forall_lt _ _ one_pos fun d _ => ?_
  rw [norm_mul, norm_prod]
  refine lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) ?_) (h d)
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (ha i)

theorem norm_evalMovedHom_le_one {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} {a : Fin N → Ω} (ha : ∀ i, ‖a i‖ ≤ 1) (φ : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω)
    (p : MvPolynomial (Fin N) B) (h : ∀ d, ‖φ (p.coeff d)‖ ≤ 1) : ‖evalMovedHom φ a p‖ ≤ 1 := by
  rw [evalMovedHom_eq_sum]
  refine norm_sum_le_of_forall_le _ _ zero_le_one fun d _ => ?_
  rw [norm_mul, norm_prod]
  refine le_trans (mul_le_of_le_one_right (norm_nonneg _) ?_) (h d)
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (ha i)

theorem evalAlgHom_eq_evalMovedHom_val (B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (a : Fin N → Ω) (p : MvPolynomial (Fin N) B) :
    evalAlgHom B a p = evalMovedHom (B.val) a p := by
  rw [evalAlgHom_apply, evalMovedHom, coe_eval₂Hom]

theorem norm_evalAlgHom_lt_one {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} {a : Fin N → Ω} (ha : ∀ i, ‖a i‖ ≤ 1)
    (p : MvPolynomial (Fin N) B) (h : ∀ d, ‖((p.coeff d : B) : Ω)‖ < 1) : ‖evalAlgHom B a p‖ < 1 := by
  rw [evalAlgHom_eq_evalMovedHom_val]
  exact norm_evalMovedHom_lt_one ha _ p h

theorem exists_norm_coeff_eq_one_of_norm_evalAlgHom_eq_one {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} {a : Fin N → Ω} (ha : ∀ i, ‖a i‖ ≤ 1)
    (hB1 : ∀ f ∈ B, ‖f‖ ≤ 1) (p : MvPolynomial (Fin N) B) (h : ‖evalAlgHom B a p‖ = 1) :
    ∃ d, ‖((p.coeff d : B) : Ω)‖ = 1 := by
  by_contra hc
  push Not at hc
  have hlt := norm_evalAlgHom_lt_one ha p fun d => lt_of_le_of_ne (hB1 _ (p.coeff d).2) (hc d)
  rw [h] at hlt
  exact lt_irrefl _ hlt

theorem norm_coeff_le_norm_evalMovedHom {F : IntermediateField k Ω} {a : Fin N → Ω} (hG : IsGaussTuple (normValuation Ω) F.val a 1)
    {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (φ : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hφ : ∀ x, φ x ∈ F) (p : MvPolynomial (Fin N) B) (d : Fin N →₀ ℕ) :
    ‖φ (p.coeff d)‖ ≤ ‖evalMovedHom φ a p‖ := by
  have ha1 := norm_eq_one_of_isGaussTuple hG
  let φF : B →+* F := (φ : B →+* Ω).codRestrict F.toSubalgebra hφ
  have h := (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.norm_le_norm_eval₂_of_isGaussTuple hG).2 (MvPolynomial.map φF p) d
  rw [MvPolynomial.coeff_map, MvPolynomial.eval₂_map] at h
  have hp : ‖∏ i, a i ^ d i‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun i _ => by rw [norm_pow, ha1, one_pow]
  rw [hp, mul_one, show ((F.val : F →+* Ω).comp φF) = (φ : B →+* Ω) from RingHom.ext fun _ => rfl] at h
  exact h

end
end ChartExtension
end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
