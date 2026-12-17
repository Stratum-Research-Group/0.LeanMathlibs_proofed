import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.CutOutByMinors.CoeffPolynomial
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsCommonCenterOfGaussExtensions
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {s : ℕ}
  {η η₁ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint vk K} {η' η₁' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint vk K'} {R : Subalgebra vk.integer K} {i : K →ₐ[k] K'} {v : Fin s → K'} {c : Fin s → ℝ}

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableBlowups.ExistsCommonCenterOfGaussExtensions.toFun_eq_gaussNorm_of_mem_adjoin {σ : Type} (hη : η.R = ⊤) (hη₁ : η₁.R = ⊤) (hR' : η'.R = ⊤) (hR₁' : η₁'.R = ⊤)
    (hc : ∀ a, 0 < c a ∧ c a < 1) (hcen : η.HasCenter R) (hG : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsGaussExtension i v c η η') (hG₁ : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsGaussExtension i v c η₁ η₁')
    (τ : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PowerSeriesHom vk K σ) (τ' : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PowerSeriesHom vk K' σ) (hk : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MapsCoeffsInto τ R) (hga : ∀ f ∈ R, η₁.v f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η (τ f))
    (hE : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsExtensionFixing i v τ τ') {g : K'} (hg : g ∈ Algebra.adjoin vk.integer (i '' (R : Set K) ∪ Set.range v)) :
    η₁'.v g = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η' (τ' g) := by
  obtain ⟨P, hP, rfl⟩ := Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.exists_mvPolynomial_of_mem_adjoin i v R g hg
  have hc' : ∀ a, 0 < c a ∧ c a ≤ 1 := fun a => ⟨(hc a).1, (hc a).2.le⟩
  have h0 : ∀ a, 0 ≤ c a := fun a => (hc a).1.le
  have hvc : (fun a => η'.v (v a)) = c := funext hG.2.2.1
  have hvc₁ : (fun a => η₁'.v (v a)) = c := funext hG₁.2.2.1
  have hcP : ∀ e d, (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableBlowups.ExistsCommonCenterOfGaussExtensions.coeffPolynomial τ P e).coeff d ∈ R := fun e d => by rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableBlowups.ExistsCommonCenterOfGaussExtensions.coeffPolynomial_coeff]; exact hk _ (hP d) e
  have hb' : BddAbove (Set.range fun e => η'.v (coeff e (τ' (MvPolynomial.eval₂ (i : K →+* K') v P)))) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨e, rfl⟩
    simp only
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableBlowups.ExistsCommonCenterOfGaussExtensions.coeff_apply_eval₂_eq_eval₂_coeffPolynomial τ τ' hE]
    exact Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.toFun_le_one_of_mem_adjoin hG hc' hR' hcen _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableBlowups.ExistsCommonCenterOfGaussExtensions.eval₂_mem_adjoin i v _ (hcP e))
  have hbτ : ∀ f ∈ R, BddAbove (Set.range fun e => η.v (coeff e (τ f))) := fun f hf => by
    refine ⟨1, ?_⟩
    rintro _ ⟨e, rfl⟩
    exact (hcen.2 _ (hk f hf e)).1
  apply le_antisymm
  · refine Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.toFun_eval₂_le hR₁' i v P _ (Real.iSup_nonneg fun e => η'.nonneg _) fun d => ?_
    rw [← hG₁.1.2, hvc₁, hga _ (hP d)]
    show (⨆ e, η.v (coeff e (τ (P.coeff d)))) * Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.radiusPow c d ≤ ⨆ e, η'.v (coeff e (τ' _))
    rw [Real.iSup_mul_of_nonneg (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.radiusPow_nonneg h0 d)]
    refine ciSup_le fun e => ?_
    have := hG.2.2.2 (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableBlowups.ExistsCommonCenterOfGaussExtensions.coeffPolynomial τ P e) (fun d => Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.mem_support_of_support_eq_top hη _) d
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableBlowups.ExistsCommonCenterOfGaussExtensions.coeffPolynomial_coeff] at this
    refine this.trans ?_
    rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableBlowups.ExistsCommonCenterOfGaussExtensions.coeff_apply_eval₂_eq_eval₂_coeffPolynomial τ τ' hE]
    exact le_ciSup hb' e
  · refine ciSup_le fun e => ?_
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableBlowups.ExistsCommonCenterOfGaussExtensions.coeff_apply_eval₂_eq_eval₂_coeffPolynomial τ τ' hE]
    refine Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.toFun_eval₂_le hR' i v _ _ (η₁'.nonneg _) fun d => ?_
    rw [← hG.1.2, hvc, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableBlowups.ExistsCommonCenterOfGaussExtensions.coeffPolynomial_coeff]
    calc η.v (coeff e (τ (P.coeff d))) * Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.radiusPow c d ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η (τ (P.coeff d)) * Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.radiusPow c d :=
          mul_le_mul_of_nonneg_right (le_ciSup (hbτ _ (hP d)) e) (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.radiusPow_nonneg h0 d)
      _ = η₁.v (P.coeff d) * Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.radiusPow c d := by rw [hga _ (hP d)]
      _ ≤ _ := by
        have := hG₁.2.2.2 P (fun d => Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.mem_support_of_support_eq_top hη₁ _) d
        rw [hG₁.1.2] at this
        rw [hG₁.1.2]; exact this

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsCommonCenterOfGaussExtensions
