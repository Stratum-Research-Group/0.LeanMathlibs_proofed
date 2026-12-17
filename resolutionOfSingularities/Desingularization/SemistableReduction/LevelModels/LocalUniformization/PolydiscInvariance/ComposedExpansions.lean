import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.SeparablyGeneratedTranscendental
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BallGaussPointProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PushedValuationInvariant
universe u
variable {k L : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field L] [Algebra k L] {σ σ' : Type}

lemma composeExpansions_eq_C_mul_one_add_X_inl (τ₁ : PowerSeriesHom vk L σ) (τ₂ : L → MvPowerSeries σ' L) (g : L) (a : σ) (h2 : τ₂ g = C g)
    (h1 : τ₁ g = C g * (1 + X a)) : composeExpansions τ₁ τ₂ g = C g * (1 + X (Sum.inl a)) := by
  classical
  ext d
  obtain ⟨⟨a', b'⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective d
  rw [coeff_composeExpansions, h2, coeff_C]
  simp only [coeff_C_mul, map_add, coeff_one, coeff_X, sumFinsuppEquivProdFinsupp_symm_eq_zero_iff, sumFinsuppEquivProdFinsupp_symm_eq_single_inl_iff]
  by_cases hb : b' = 0
  · subst hb
    simp [h1, coeff_C_mul, coeff_one, coeff_X]
  · simp [hb]

lemma composeExpansions_eq_C_add_X_inl (τ₁ : PowerSeriesHom vk L σ) (τ₂ : L → MvPowerSeries σ' L) (g : L) (a : σ) (h2 : τ₂ g = C g)
    (h1 : τ₁ g = C g + X a) : composeExpansions τ₁ τ₂ g = C g + X (Sum.inl a) := by
  classical
  ext d
  obtain ⟨⟨a', b'⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective d
  rw [coeff_composeExpansions, h2, coeff_C]
  simp only [map_add, coeff_C, coeff_X, sumFinsuppEquivProdFinsupp_symm_eq_zero_iff, sumFinsuppEquivProdFinsupp_symm_eq_single_inl_iff]
  by_cases hb : b' = 0
  · subst hb
    simp [h1, coeff_C, coeff_X]
  · simp [hb]

lemma composeExpansions_eq_C_mul_one_add_X_inr (τ₁ : PowerSeriesHom vk L σ) (τ₂ : L → MvPowerSeries σ' L) (g : L) (b : σ') (h2 : τ₂ g = C g * (1 + X b))
    (h1 : τ₁ g = C g) : composeExpansions τ₁ τ₂ g = C g * (1 + X (Sum.inr b)) := by
  classical
  ext d
  obtain ⟨⟨a', b'⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective d
  have hs : (Finsupp.single b 1 : σ' →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  rw [coeff_composeExpansions, h2]
  simp only [coeff_C_mul, map_add, coeff_one, coeff_X, sumFinsuppEquivProdFinsupp_symm_eq_zero_iff, sumFinsuppEquivProdFinsupp_symm_eq_single_inr_iff]
  by_cases hb : b' = 0
  · subst hb
    simp [h1, coeff_C, Ne.symm hs]
  · by_cases hb' : b' = Finsupp.single b 1
    · subst hb'
      simp [h1, coeff_C, hs]
    · simp [hb, hb']

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BallGaussPointProperties
