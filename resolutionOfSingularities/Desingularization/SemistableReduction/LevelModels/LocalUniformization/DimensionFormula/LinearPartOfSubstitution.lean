import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogTranslationSubstitution
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

namespace TaylorCoordinateChanges
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem det_mem {n : Type} [Fintype n] [DecidableEq n] (R : Subalgebra vk.integer K) (A : Matrix n n K)
    (h : ∀ i j, A i j ∈ R) : A.det ∈ R := by
  rw [Matrix.det_apply]
  refine Subalgebra.sum_mem _ fun σ _ => ?_
  rw [Units.smul_def]
  exact zsmul_mem (Subalgebra.prod_mem _ fun i _ => h _ _) _

theorem eq_X_of_subst_fixes_isTaylorMap {r c d : ℕ} (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K)
    (τ : K →ₐ[k] MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K) (hτ : IsTaylorMap (k := k) e y W 1 τ)
    (D : (Fin r ⊕ Fin c ⊕ Fin d) → MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K)
    (hD0 : ∀ i, constantCoeff (D i) = 0) (hfix : ∀ f, τ f = subst D (τ f)) : ∀ i, D i = X i := by
  have ha : HasSubst D := hasSubst_of_constantCoeff_zero hD0
  rintro (j | j | j)
  · have h := hfix (e j)
    rw [hτ.2.1 j, subst_mul ha, subst_C, subst_add ha, subst_mul ha, subst_C, subst_X ha, subst_one] at h
    simp only [map_one, one_mul] at h
    have hu : C ((e j : K)⁻¹) * C (e j : K) = (1 : MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K) := by
      rw [← map_mul, inv_mul_cancel₀ (Units.ne_zero _), map_one]
    linear_combination (-(C ((e j : K)⁻¹))) * h + (X (Sum.inl j) - D (Sum.inl j)) * hu
  · have h := hfix (y j)
    rw [hτ.2.2.1 j, subst_add ha, subst_C, subst_mul ha, subst_C, subst_X ha] at h
    simp only [map_one, one_mul] at h
    linear_combination -h
  · have h := hfix (W j)
    rw [hτ.2.2.2 j, subst_add ha, subst_C, subst_mul ha, subst_C, subst_X ha] at h
    simp only [map_one, one_mul] at h
    linear_combination -h

theorem isUnitIn_det_linearPart_of_subst_inverse (hSA : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffSpanProperties vk) (R : Subalgebra vk.integer K) {σ₁ σ₂ : Type} [Fintype σ₁] [DecidableEq σ₁]
    [Fintype σ₂] [DecidableEq σ₂] (cc : σ₂ → MvPowerSeries σ₁ K) (cc' : σ₁ → MvPowerSeries σ₂ K)
    (hcc : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HasCoeffsInWithoutConstant (R : Set K) cc) (hcc' : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HasCoeffsInWithoutConstant (R : Set K) cc')
    (hid : ∀ i, subst cc (cc' i) = X i) (h : σ₁ ≃ σ₂) :
    IsUnitIn R (Matrix.det (Matrix.of fun i l : σ₂ => coeff (Finsupp.single (h.symm l) 1) (cc i))) := by
  set A : Matrix σ₂ σ₂ K := Matrix.of fun i l : σ₂ => coeff (Finsupp.single (h.symm l) 1) (cc i) with hA
  set B : Matrix σ₂ σ₂ K := Matrix.of fun l i : σ₂ => coeff (Finsupp.single i 1) (cc' (h.symm l)) with hB
  have hBA : B * A = 1 := by
    ext l m
    rw [Matrix.mul_apply]
    have := (hSA.subst_lin (c := cc) (cc' (h.symm l)) (h.symm m) (fun i => (hcc i).2)).2
    rw [hid, coeff_X] at this
    simp only [hA, hB, Matrix.of_apply]
    rw [← this, Matrix.one_apply]
    by_cases hlm : l = m
    · subst hlm; simp
    · have : Finsupp.single (h.symm m) 1 ≠ Finsupp.single (h.symm l) 1 := by
        intro he
        exact hlm (h.symm.injective ((Finsupp.single_left_inj one_ne_zero).1 he)).symm
      rw [if_neg this, if_neg hlm]
  have hdet : B.det * A.det = 1 := by rw [← Matrix.det_mul, hBA, Matrix.det_one]
  have hAR : A.det ∈ R := det_mem R A fun i l => (hcc i).1 _
  have hBR : B.det ∈ R := det_mem R B fun l i => (hcc' _).1 _
  have hne : A.det ≠ 0 := right_ne_zero_of_mul_eq_one hdet
  refine ⟨hAR, hne, ?_⟩
  rw [← eq_inv_of_mul_eq_one_left hdet]
  exact hBR

end TaylorCoordinateChanges
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
