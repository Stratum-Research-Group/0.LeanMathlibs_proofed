import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.MovesBoundaryByUnits
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace CompatibleIsometry
open Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

variable {Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y} {g : Ω ≃ₐ[k] Ω}

theorem isGaussTuple_params_append_shiftVar (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Z.Qb.fieldRange.val (Fin.append a Y.c) 1 := by
  have hle : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams Y.Q.fieldRange (Fin.append a Y.c) ≤
      Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange := by
    refine sup_le le_sup_right (IntermediateField.adjoin_le_iff.2 ?_)
    rintro _ ⟨i, rfl⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
      exact (le_sup_right.trans (le_sup_left.trans le_sup_left) :
          _ ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange)
        (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)
    · rw [Fin.append_right]
      exact (le_sup_right.trans le_sup_left :
          _ ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange)
        (IntermediateField.subset_adjoin k _
          ⟨Fin.natAdd 1 (Fin.natAdd X.e i), by rw [Fin.append_right, Fin.append_right]⟩)
  exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.isGaussTuple_of_le (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.fieldRange_le_adjoinParams Z.Qb Y.Q Z.Qb_Q Z.Qb_b)
    (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.isGaussTuple_adjoinParams_swap Y.gauss₁ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.isGaussTuple_of_le hle Z.gauss))

theorem norm_mul_sub_mul_lt_one {x x' y y' : Ω} (hx : ‖x‖ ≤ 1) (hy' : ‖y'‖ ≤ 1) (h1 : ‖x - x'‖ < 1) (h2 : ‖y - y'‖ < 1) :
    ‖x * y - x' * y'‖ < 1 := by
  have e : x * y - x' * y' = x * (y - y') + (x - x') * y' := by ring
  rw [e]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
  · rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hx) h2
  · rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hy') h1

theorem norm_prod_pow_sub_prod_pow_lt_one {ι : Type*} (S : Finset ι) (x y : ι → Ω) (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    (h : ∀ i, ‖x i - y i‖ < 1) (d : ι → ℕ) : ‖∏ i ∈ S, x i ^ d i - ∏ i ∈ S, y i ^ d i‖ < 1 := by
  classical
  have hxn : ∀ i (m : ℕ), ‖x i ^ m‖ ≤ 1 := fun i m => by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hx i)
  have hyn : ∀ i (m : ℕ), ‖y i ^ m‖ ≤ 1 := fun i m => by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hy i)
  have hyp : ∀ T : Finset ι, ‖∏ i ∈ T, y i ^ d i‖ ≤ 1 := fun T => by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun l _ => hyn l _)
  have hp : ∀ i (m : ℕ), ‖x i ^ m - y i ^ m‖ < 1 := by
    intro i m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ]
      exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.norm_mul_sub_mul_lt_one (hxn i m) (hy i) ih (h i)
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.norm_mul_sub_mul_lt_one (hxn i _) (hyp S) (hp i _) ih

theorem norm_eval₂_sub_eval₂_lt_one {R : Type*} [CommRing R] {M : ℕ} (P P₀ : R →+* Ω) (v v₀ : Fin M → Ω)
    (hP : ∀ r, ‖P r - P₀ r‖ < 1) (hP₀ : ∀ r, ‖P₀ r‖ ≤ 1) (hv : ∀ i, ‖v i‖ ≤ 1) (hv₀ : ∀ i, ‖v₀ i‖ ≤ 1)
    (hvv : ∀ i, ‖v i - v₀ i‖ < 1) (Q : MvPolynomial (Fin M) R) : ‖eval₂ P v Q - eval₂ P₀ v₀ Q‖ < 1 := by
  rw [eval₂_eq', eval₂_eq', ← Finset.sum_sub_distrib]
  refine Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.norm_sum_lt_one _ _ fun d _ => ?_
  have e : P (Q.coeff d) * ∏ i, v i ^ d i - P₀ (Q.coeff d) * ∏ i, v₀ i ^ d i =
      (P (Q.coeff d) - P₀ (Q.coeff d)) * ∏ i, v i ^ d i +
        P₀ (Q.coeff d) * (∏ i, v i ^ d i - ∏ i, v₀ i ^ d i) := by
    ring
  rw [e]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
  · have hvp : ‖∏ i, v i ^ d i‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun l _ => by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (hv l))
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hvp) (hP _)
  · rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hP₀ _))
      (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.norm_prod_pow_sub_prod_pow_lt_one _ v v₀ hv hv₀ hvv d)

theorem algHom_sup_adjoin_apply_eq_eval₂ {R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω} {M : ℕ} {x : Fin M → Ω} (ψ : (R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range x) : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω)
    (h : (R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range x) : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω)) (Q : MvPolynomial (Fin M) R)
    (hQ : (h : Ω) = eval₂ (R.val : R →+* Ω) x Q) :
    ψ h = eval₂ ((ψ : _ →+* Ω).comp (Subalgebra.inclusion (le_sup_left : R ≤ R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range x))).toRingHom)
      (fun i => ψ ⟨x i, (le_sup_right : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range x) ≤ R ⊔ _) (Algebra.subset_adjoin ⟨i, rfl⟩)⟩) Q := by
  have e : h = eval₂ (Subalgebra.inclusion (le_sup_left : R ≤ R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range x))).toRingHom
      (fun i => (⟨x i, (le_sup_right : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range x) ≤ R ⊔ _) (Algebra.subset_adjoin ⟨i, rfl⟩)⟩ :
        (R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range x) : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω))) Q := by
    apply Subtype.ext
    rw [hQ]
    have := MvPolynomial.eval₂_comp_left (R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range x) : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω).val.toRingHom
      (Subalgebra.inclusion (le_sup_left : R ≤ R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range x))).toRingHom
      (fun i => (⟨x i, (le_sup_right : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range x) ≤ R ⊔ _) (Algebra.subset_adjoin ⟨i, rfl⟩)⟩ :
        (R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range x) : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω))) Q
    exact this.symm
  rw [e]
  exact MvPolynomial.eval₂_comp_left ψ.toRingHom _ _ Q

end
end CompatibleIsometry
end BallDynamics
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
