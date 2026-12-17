import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PowerSeriesSubstitution
open MvPowerSeries Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TranslationGroupLaw
universe u

section
variable {σ : Type} [DecidableEq σ]

noncomputable abbrev sumExponentEquiv (σ : Type) : (σ ⊕ σ →₀ ℕ) ≃ (σ →₀ ℕ) × (σ →₀ ℕ) := Finsupp.sumFinsuppEquivProdFinsupp

theorem sumExponentEquiv_symm_zero_zero : (sumExponentEquiv σ).symm (0, 0) = 0 := by
  ext j; rcases j with j | j <;> simp

theorem sumExponentEquiv_symm_single_zero (i : σ) : (sumExponentEquiv σ).symm (Finsupp.single i 1, 0) = Finsupp.single (Sum.inl i) 1 := by
  ext j; rcases j with j | j <;> simp [Finsupp.single_apply]

theorem sumExponentEquiv_symm_zero_single (i : σ) : (sumExponentEquiv σ).symm (0, Finsupp.single i 1) = Finsupp.single (Sum.inr i) 1 := by
  ext j; rcases j with j | j <;> simp [Finsupp.single_apply]

theorem sumExponentEquiv_symm_single_single (i : σ) : (sumExponentEquiv σ).symm (Finsupp.single i 1, Finsupp.single i 1) =
    Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1 := by
  ext j; rcases j with j | j <;> simp [Finsupp.single_apply]

variable {K : Type u} [Field K]

theorem coeff_sumExponentEquiv_symm_monomial (a b a' b' : σ →₀ ℕ) (c : K) :
    coeff ((sumExponentEquiv σ).symm (a, b)) (monomial ((sumExponentEquiv σ).symm (a', b')) c) = if a = a' ∧ b = b' then c else 0 := by
  rw [coeff_monomial]
  exact if_congr ((sumExponentEquiv σ).symm.injective.eq_iff.trans Prod.ext_iff) rfl rfl

theorem C_mul_X_eq_monomial {τ : Type} (c : K) (i : τ) : (C c * X i : MvPowerSeries τ K) = monomial (Finsupp.single i 1) c := by
  rw [X_def, ← monomial_zero_eq_C_apply, monomial_mul_monomial, zero_add, mul_one]

theorem monomial_zero_zero_eq_C (c : K) : (monomial ((sumExponentEquiv σ).symm (0, 0)) c : MvPowerSeries (σ ⊕ σ) K) = C c := by
  rw [sumExponentEquiv_symm_zero_zero, monomial_zero_eq_C_apply]

theorem monomial_single_zero_eq_C_mul_X_inl (i : σ) (c : K) : (monomial ((sumExponentEquiv σ).symm (Finsupp.single i 1, 0)) c : MvPowerSeries (σ ⊕ σ) K) =
    C c * X (Sum.inl i) := by rw [sumExponentEquiv_symm_single_zero, C_mul_X_eq_monomial]

theorem monomial_zero_single_eq_C_mul_X_inr (i : σ) (c : K) : (monomial ((sumExponentEquiv σ).symm (0, Finsupp.single i 1)) c : MvPowerSeries (σ ⊕ σ) K) =
    C c * X (Sum.inr i) := by rw [sumExponentEquiv_symm_zero_single, C_mul_X_eq_monomial]

theorem monomial_single_single_eq_C_mul_X_mul_X (i : σ) (c : K) : (monomial ((sumExponentEquiv σ).symm (Finsupp.single i 1, Finsupp.single i 1)) c :
    MvPowerSeries (σ ⊕ σ) K) = C c * X (Sum.inl i) * X (Sum.inr i) := by
  rw [sumExponentEquiv_symm_single_single, X_def, X_def, ← monomial_zero_eq_C_apply, monomial_mul_monomial, monomial_mul_monomial]
  simp

theorem coeff_sumFinsuppEquivProdFinsupp_symm_composeExpansions {σ₁ σ₂ : Type} (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K) (f : K)
    (a : σ₁ →₀ ℕ) (b : σ₂ →₀ ℕ) :
    coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b)) (composeExpansions τ₁ τ₂ f) = coeff a (τ₁ (coeff b (τ₂ f))) := by
  change composeExpansions τ₁ τ₂ f _ = _
  simp [composeExpansions]

end

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TranslationGroupLaw
