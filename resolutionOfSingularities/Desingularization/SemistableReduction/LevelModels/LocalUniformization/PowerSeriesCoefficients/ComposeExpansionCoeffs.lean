import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BallPointConditions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PowerSeriesDeformation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ValueOneElements
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ResidueOfDegreeZeroPart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.BallPresentationGenerators
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ β : Type}

theorem coeff_composeExpansions (τ₁ : K → MvPowerSeries σ K) (τ₂ : K → MvPowerSeries β K) (f : K) (D : σ ⊕ β →₀ ℕ) :
    coeff D (composeExpansions τ₁ τ₂ f) = coeff (Finsupp.sumFinsuppEquivProdFinsupp D).1
      (τ₁ (coeff (Finsupp.sumFinsuppEquivProdFinsupp D).2 (τ₂ f))) := rfl

theorem sumFinsuppEquivProdFinsupp_zero : Finsupp.sumFinsuppEquivProdFinsupp (0 : σ ⊕ β →₀ ℕ) = (0, 0) := by
  ext <;> simp

noncomputable def extendByZeroLeft (d : β →₀ ℕ) : σ ⊕ β →₀ ℕ := Finsupp.sumFinsuppEquivProdFinsupp.symm (0, d)

theorem sumFinsuppEquivProdFinsupp_extendByZeroLeft_fst (d : β →₀ ℕ) : (Finsupp.sumFinsuppEquivProdFinsupp (extendByZeroLeft (σ := σ) d)).1 = 0 := by
  simp [extendByZeroLeft]

theorem sumFinsuppEquivProdFinsupp_extendByZeroLeft_snd (d : β →₀ ℕ) : (Finsupp.sumFinsuppEquivProdFinsupp (extendByZeroLeft (σ := σ) d)).2 = d := by
  simp [extendByZeroLeft]

theorem extendByZeroLeft_inr (d : β →₀ ℕ) (b : β) : extendByZeroLeft (σ := σ) d (Sum.inr b) = d b := by
  simp [extendByZeroLeft, Finsupp.sumFinsuppEquivProdFinsupp_symm_inr]

theorem coeff_extendByZeroLeft_composeExpansions {τ₁ : K → MvPowerSeries σ K} (h₁ : IsDeformationMap τ₁) (τ₂ : K → MvPowerSeries β K) (f : K)
    (d : β →₀ ℕ) : coeff (extendByZeroLeft d) (composeExpansions τ₁ τ₂ f) = coeff d (τ₂ f) := by
  rw [coeff_composeExpansions, sumFinsuppEquivProdFinsupp_extendByZeroLeft_fst, sumFinsuppEquivProdFinsupp_extendByZeroLeft_snd, coeff_zero_eq_constantCoeff_apply, h₁]

theorem coeff_zero_composeExpansions {τ₁ : K → MvPowerSeries σ K} (h₁ : IsDeformationMap τ₁) {τ₂ : K → MvPowerSeries β K} (h₂ : IsDeformationMap τ₂)
    (f : K) : coeff 0 (composeExpansions τ₁ τ₂ f) = f := by
  rw [coeff_composeExpansions, sumFinsuppEquivProdFinsupp_zero, coeff_zero_eq_constantCoeff_apply, h₁, coeff_zero_eq_constantCoeff_apply, h₂]

theorem composeExpansions_one (τ₁ : PowerSeriesHom vk K σ) (τ₂ : PowerSeriesHom vk K β) : composeExpansions τ₁ τ₂ 1 = 1 := by
  classical
  ext D
  rw [coeff_composeExpansions, map_one, coeff_one]
  by_cases h2 : (Finsupp.sumFinsuppEquivProdFinsupp D).2 = 0
  · rw [if_pos h2, map_one, coeff_one, coeff_one]
    by_cases h1 : (Finsupp.sumFinsuppEquivProdFinsupp D).1 = 0
    · have hD : D = 0 := by
        apply Finsupp.sumFinsuppEquivProdFinsupp.injective
        rw [sumFinsuppEquivProdFinsupp_zero]
        exact Prod.ext h1 h2
      rw [if_pos h1, if_pos hD]
    · have hD : D ≠ 0 := by
        rintro rfl
        rw [sumFinsuppEquivProdFinsupp_zero] at h1
        exact h1 rfl
      rw [if_neg h1, if_neg hD]
  · have hD : D ≠ 0 := by
      rintro rfl
      rw [sumFinsuppEquivProdFinsupp_zero] at h2
      exact h2 rfl
    rw [if_neg h2, map_zero, map_zero, coeff_one, if_neg hD]

theorem hasCoeffsIn_C_inv_mul_composeExpansions_mul {z : Subalgebra vk.integer K} (τ₁ : PowerSeriesHom vk K σ) (τ₂ : PowerSeriesHom vk K β) (hk₁ : MapsCoeffsInto τ₁ (z : Set K))
    (hk₂ : MapsCoeffsInto τ₂ (z : Set K)) {n : K} (hn : n ≠ 0) (hs₁ : ScalesByUnit (z : Set K) τ₁ n)
    (hs₂ : ScalesByUnit (z : Set K) τ₂ n) {a : K} (ha : a ∈ z) :
    HasCoeffsIn (z : Set K) (C n⁻¹ * composeExpansions τ₁ τ₂ (n * a)) := by
  intro D
  rw [coeff_C_mul, coeff_composeExpansions]
  obtain ⟨U₂, hU₂, -, he₂⟩ := hs₂
  obtain ⟨U₁, hU₁, -, he₁⟩ := hs₁
  rw [map_mul, he₂, mul_assoc, coeff_C_mul, map_mul, he₁, mul_assoc, coeff_C_mul, ← mul_assoc,
    inv_mul_cancel₀ hn, one_mul]
  exact HomogenizationCoeffs.hasCoeffsIn_mul hU₁ (hk₁ _ (HomogenizationCoeffs.hasCoeffsIn_mul hU₂ (hk₂ a ha) _)) _

theorem coeff_zero_C_inv_mul_composeExpansions_mul (τ₁ : PowerSeriesHom vk K σ) (τ₂ : PowerSeriesHom vk K β) (h₁ : IsDeformationMap τ₁) (h₂ : IsDeformationMap τ₂) {n : K} (hn : n ≠ 0)
    (a : K) : coeff 0 (C n⁻¹ * composeExpansions τ₁ τ₂ (n * a)) = a := by
  rw [coeff_C_mul, coeff_zero_composeExpansions h₁ h₂, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

theorem mul_degreeZeroPartInr_sub_mul_degreeZeroPartInr (G Y : MvPowerSeries (σ ⊕ β) K) :
    (G * Y) * degreeZeroPartInr G - G * degreeZeroPartInr (G * Y) = G * degreeZeroPartInr G * (Y - degreeZeroPartInr Y) := by
  simp only [DegreeZeroInRight.degreeZeroPartInr_eq_degreeZeroInRight, DegreeZeroInRight.degreeZeroInRight_mul]
  ring

theorem hasUnitCoeff_mul {z : Subalgebra vk.integer K} [IsLocalRing z] {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F)
    (hG : HasCoeffsIn (z : Set K) G) (hFu : HasUnitCoeff z F) (hGu : HasUnitCoeff z G) : HasUnitCoeff z (F * G) := by
  have hFG : HasCoeffsIn (z : Set K) (F * G) := HomogenizationCoeffs.hasCoeffsIn_mul hF hG
  rw [DegreeZeroInRight.hasUnitCoeff_iff_map_residue_ne_zero z _ hF] at hFu
  rw [DegreeZeroInRight.hasUnitCoeff_iff_map_residue_ne_zero z _ hG] at hGu
  rw [DegreeZeroInRight.hasUnitCoeff_iff_map_residue_ne_zero z _ hFG]
  have e : DegreeZeroInRight.liftToSubalgebra z (F * G) hFG = DegreeZeroInRight.liftToSubalgebra z F hF * DegreeZeroInRight.liftToSubalgebra z G hG :=
    DegreeZeroInRight.liftToSubalgebra_unique z _ hFG _ (by rw [map_mul, DegreeZeroInRight.map_liftToSubalgebra, DegreeZeroInRight.map_liftToSubalgebra])
  rw [e, map_mul]
  exact mul_ne_zero hFu hGu

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.BallPresentationGenerators
