import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallConditions
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PowerSeriesCoeffSpan
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GaussNormCoefficients
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ResidueOfLiftedCoefficients
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.UnitCoefficients
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ β : Type}

theorem coeff_compExpansion (τ₁ : K → MvPowerSeries σ K) (τ₂ : K → MvPowerSeries β K) (f : K) (D : σ ⊕ β →₀ ℕ) :
    coeff D (compExpansion τ₁ τ₂ f) = coeff (Finsupp.sumFinsuppEquivProdFinsupp D).1
      (τ₁ (coeff (Finsupp.sumFinsuppEquivProdFinsupp D).2 (τ₂ f))) := rfl

theorem sumFinsuppEquivProdFinsupp_zero : Finsupp.sumFinsuppEquivProdFinsupp (0 : σ ⊕ β →₀ ℕ) = (0, 0) := by
  ext <;> simp

noncomputable def sumInrFinsupp (d : β →₀ ℕ) : σ ⊕ β →₀ ℕ := Finsupp.sumFinsuppEquivProdFinsupp.symm (0, d)

theorem sumFinsuppEquivProdFinsupp_sumInrFinsupp_fst (d : β →₀ ℕ) : (Finsupp.sumFinsuppEquivProdFinsupp (sumInrFinsupp (σ := σ) d)).1 = 0 := by
  simp [sumInrFinsupp]

theorem sumFinsuppEquivProdFinsupp_sumInrFinsupp_snd (d : β →₀ ℕ) : (Finsupp.sumFinsuppEquivProdFinsupp (sumInrFinsupp (σ := σ) d)).2 = d := by
  simp [sumInrFinsupp]

theorem sumInrFinsupp_apply_inr (d : β →₀ ℕ) (b : β) : sumInrFinsupp (σ := σ) d (Sum.inr b) = d b := by
  simp [sumInrFinsupp, Finsupp.sumFinsuppEquivProdFinsupp_symm_inr]

theorem coeff_sumInrFinsupp_compExpansion {τ₁ : K → MvPowerSeries σ K} (h₁ : IsConstantCoeffSection τ₁) (τ₂ : K → MvPowerSeries β K) (f : K)
    (d : β →₀ ℕ) : coeff (sumInrFinsupp d) (compExpansion τ₁ τ₂ f) = coeff d (τ₂ f) := by
  rw [coeff_compExpansion, sumFinsuppEquivProdFinsupp_sumInrFinsupp_fst, sumFinsuppEquivProdFinsupp_sumInrFinsupp_snd, coeff_zero_eq_constantCoeff_apply, h₁]

theorem coeff_zero_compExpansion {τ₁ : K → MvPowerSeries σ K} (h₁ : IsConstantCoeffSection τ₁) {τ₂ : K → MvPowerSeries β K} (h₂ : IsConstantCoeffSection τ₂)
    (f : K) : coeff 0 (compExpansion τ₁ τ₂ f) = f := by
  rw [coeff_compExpansion, sumFinsuppEquivProdFinsupp_zero, coeff_zero_eq_constantCoeff_apply, h₁, coeff_zero_eq_constantCoeff_apply, h₂]

theorem compExpansion_one (τ₁ : PowerSeriesHom k K σ) (τ₂ : PowerSeriesHom k K β) : compExpansion τ₁ τ₂ 1 = 1 := by
  classical
  ext D
  rw [coeff_compExpansion, map_one, coeff_one]
  by_cases h2 : (Finsupp.sumFinsuppEquivProdFinsupp D).2 = 0
  · rw [if_pos h2, map_one, coeff_one, coeff_one]
    by_cases h1 : (Finsupp.sumFinsuppEquivProdFinsupp D).1 = 0
    · have : D = 0 := by
        apply Finsupp.sumFinsuppEquivProdFinsupp.injective
        rw [sumFinsuppEquivProdFinsupp_zero]; exact Prod.ext h1 h2
      rw [if_pos h1, if_pos this]
    · have : D ≠ 0 := by rintro rfl; rw [sumFinsuppEquivProdFinsupp_zero] at h1; exact h1 rfl
      rw [if_neg h1, if_neg this]
  · have : D ≠ 0 := by rintro rfl; rw [sumFinsuppEquivProdFinsupp_zero] at h2; exact h2 rfl
    rw [if_neg h2, map_zero, map_zero, coeff_one, if_neg this]

theorem hasCoeffsIn_C_inv_mul_compExpansion_mul {z : Subalgebra k K} (τ₁ : PowerSeriesHom k K σ) (τ₂ : PowerSeriesHom k K β) (hk₁ : Preserves τ₁ (z : Set K))
    (hk₂ : Preserves τ₂ (z : Set K)) {n : K} (hn : n ≠ 0) (hs₁ : IsUnitMultiple (z : Set K) τ₁ n)
    (hs₂ : IsUnitMultiple (z : Set K) τ₂ n) {a : K} (ha : a ∈ z) :
    HasCoeffsIn (z : Set K) (C n⁻¹ * compExpansion τ₁ τ₂ (n * a)) := by
  intro D
  rw [coeff_C_mul, coeff_compExpansion]
  obtain ⟨U₂, hU₂, -, he₂⟩ := hs₂
  obtain ⟨U₁, hU₁, -, he₁⟩ := hs₁
  rw [map_mul, he₂, mul_assoc, coeff_C_mul, map_mul, he₁, mul_assoc, coeff_C_mul, ← mul_assoc,
    inv_mul_cancel₀ hn, one_mul]
  exact RescaledCoefficients.hasCoeffsIn_mul hU₁ (hk₁ _ (RescaledCoefficients.hasCoeffsIn_mul hU₂ (hk₂ a ha) _)) _

theorem coeff_zero_C_inv_mul_compExpansion_mul (τ₁ : PowerSeriesHom k K σ) (τ₂ : PowerSeriesHom k K β) (h₁ : IsConstantCoeffSection τ₁) (h₂ : IsConstantCoeffSection τ₂) {n : K} (hn : n ≠ 0)
    (a : K) : coeff 0 (C n⁻¹ * compExpansion τ₁ τ₂ (n * a)) = a := by
  rw [coeff_C_mul, coeff_zero_compExpansion h₁ h₂, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

theorem mul_inrDegreeZeroPart_sub_eq_mul_sub (G Y : MvPowerSeries (σ ⊕ β) K) :
    (G * Y) * inrDegreeZeroPart G - G * inrDegreeZeroPart (G * Y) = G * inrDegreeZeroPart G * (Y - inrDegreeZeroPart Y) := by
  simp only [DegreeZeroParts.inrDegreeZeroPart_eq_of_field, DegreeZeroParts.inrDegreeZeroPart_mul]
  ring

theorem hasUnitCoeff_mul {z : Subalgebra k K} [IsLocalRing z] {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F)
    (hG : HasCoeffsIn (z : Set K) G) (hFu : HasUnitCoeff z F) (hGu : HasUnitCoeff z G) : HasUnitCoeff z (F * G) := by
  have hFG : HasCoeffsIn (z : Set K) (F * G) := RescaledCoefficients.hasCoeffsIn_mul hF hG
  rw [DegreeZeroParts.hasUnitCoeff_iff_map_residue_ne_zero z _ hF] at hFu
  rw [DegreeZeroParts.hasUnitCoeff_iff_map_residue_ne_zero z _ hG] at hGu
  rw [DegreeZeroParts.hasUnitCoeff_iff_map_residue_ne_zero z _ hFG]
  have e : DegreeZeroParts.liftCoeffs z (F * G) hFG = DegreeZeroParts.liftCoeffs z F hF * DegreeZeroParts.liftCoeffs z G hG :=
    DegreeZeroParts.liftCoeffs_eq_of_map_eq z _ hFG _ (by rw [map_mul, DegreeZeroParts.map_liftCoeffs, DegreeZeroParts.map_liftCoeffs])
  rw [e, map_mul]
  exact mul_ne_zero hFu hGu

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.UnitCoefficients
