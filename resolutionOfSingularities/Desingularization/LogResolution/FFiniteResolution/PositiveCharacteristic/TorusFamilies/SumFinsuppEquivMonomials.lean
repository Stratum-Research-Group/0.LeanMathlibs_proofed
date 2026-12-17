import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.SubstitutionComposition
open MvPowerSeries Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesHomExtension
universe u

section
variable {σ : Type} [DecidableEq σ]

noncomputable abbrev sumFinsuppEquiv (σ : Type) : (σ ⊕ σ →₀ ℕ) ≃ (σ →₀ ℕ) × (σ →₀ ℕ) := Finsupp.sumFinsuppEquivProdFinsupp

theorem sumFinsuppEquiv_symm_zero_zero : (sumFinsuppEquiv σ).symm (0, 0) = 0 := by
  ext j; rcases j with j | j <;> simp

theorem sumFinsuppEquiv_symm_single_zero (i : σ) : (sumFinsuppEquiv σ).symm (Finsupp.single i 1, 0) = Finsupp.single (Sum.inl i) 1 := by
  ext j; rcases j with j | j <;> simp [Finsupp.single_apply]

theorem sumFinsuppEquiv_symm_zero_single (i : σ) : (sumFinsuppEquiv σ).symm (0, Finsupp.single i 1) = Finsupp.single (Sum.inr i) 1 := by
  ext j; rcases j with j | j <;> simp [Finsupp.single_apply]

theorem sumFinsuppEquiv_symm_single_single (i : σ) : (sumFinsuppEquiv σ).symm (Finsupp.single i 1, Finsupp.single i 1) =
    Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1 := by
  ext j; rcases j with j | j <;> simp [Finsupp.single_apply]

variable {K : Type u} [Field K]

theorem coeff_sumFinsuppEquiv_symm_monomial (a b a' b' : σ →₀ ℕ) (c : K) :
    coeff ((sumFinsuppEquiv σ).symm (a, b)) (monomial ((sumFinsuppEquiv σ).symm (a', b')) c) = if a = a' ∧ b = b' then c else 0 := by
  rw [coeff_monomial]
  exact if_congr ((sumFinsuppEquiv σ).symm.injective.eq_iff.trans Prod.ext_iff) rfl rfl

theorem C_mul_X_eq_monomial {τ : Type} (c : K) (i : τ) : (C c * X i : MvPowerSeries τ K) = monomial (Finsupp.single i 1) c := by
  rw [X_def, ← monomial_zero_eq_C_apply, monomial_mul_monomial, zero_add, mul_one]

theorem monomial_sumFinsuppEquiv_symm_zero_zero (c : K) : (monomial ((sumFinsuppEquiv σ).symm (0, 0)) c : MvPowerSeries (σ ⊕ σ) K) = C c := by
  rw [sumFinsuppEquiv_symm_zero_zero, monomial_zero_eq_C_apply]

theorem monomial_sumFinsuppEquiv_symm_single_zero (i : σ) (c : K) : (monomial ((sumFinsuppEquiv σ).symm (Finsupp.single i 1, 0)) c : MvPowerSeries (σ ⊕ σ) K) =
    C c * X (Sum.inl i) := by rw [sumFinsuppEquiv_symm_single_zero, C_mul_X_eq_monomial]

theorem monomial_sumFinsuppEquiv_symm_zero_single (i : σ) (c : K) : (monomial ((sumFinsuppEquiv σ).symm (0, Finsupp.single i 1)) c : MvPowerSeries (σ ⊕ σ) K) =
    C c * X (Sum.inr i) := by rw [sumFinsuppEquiv_symm_zero_single, C_mul_X_eq_monomial]

theorem monomial_sumFinsuppEquiv_symm_single_single (i : σ) (c : K) : (monomial ((sumFinsuppEquiv σ).symm (Finsupp.single i 1, Finsupp.single i 1)) c :
    MvPowerSeries (σ ⊕ σ) K) = C c * X (Sum.inl i) * X (Sum.inr i) := by
  rw [sumFinsuppEquiv_symm_single_single, X_def, X_def, ← monomial_zero_eq_C_apply, monomial_mul_monomial, monomial_mul_monomial]
  simp

theorem coeff_sumFinsuppEquiv_symm_compExpansion {σ₁ σ₂ : Type} (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K) (f : K)
    (a : σ₁ →₀ ℕ) (b : σ₂ →₀ ℕ) :
    coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b)) (compExpansion τ₁ τ₂ f) = coeff a (τ₁ (coeff b (τ₂ f))) := by
  change compExpansion τ₁ τ₂ f _ = _
  simp [compExpansion]

end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesHomExtension
