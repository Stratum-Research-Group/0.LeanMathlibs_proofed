import Desingularization.SemistableReduction.SeriesFamilies.BallRankConditionDefs
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.SemistableReduction.SeriesFamilies.ValueOneUnits
import Desingularization.SemistableReduction.SeriesFamilies.ResidueOfLiftedConstantPart
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.BallSubstitutions
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ β : Type}

theorem coeff_compExpand (τ₁ : K → MvPowerSeries σ K) (τ₂ : K → MvPowerSeries β K) (f : K) (D : σ ⊕ β →₀ ℕ) :
    coeff D (compExpand τ₁ τ₂ f) = coeff (Finsupp.sumFinsuppEquivProdFinsupp D).1
      (τ₁ (coeff (Finsupp.sumFinsuppEquivProdFinsupp D).2 (τ₂ f))) := rfl

theorem sumFinsuppEquivProdFinsupp_zero : Finsupp.sumFinsuppEquivProdFinsupp (0 : σ ⊕ β →₀ ℕ) = (0, 0) := by
  ext <;> simp

noncomputable def inrMultiIndex (d : β →₀ ℕ) : σ ⊕ β →₀ ℕ := Finsupp.sumFinsuppEquivProdFinsupp.symm (0, d)

theorem fst_inrMultiIndex (d : β →₀ ℕ) : (Finsupp.sumFinsuppEquivProdFinsupp (inrMultiIndex (σ := σ) d)).1 = 0 := by
  simp [inrMultiIndex]

theorem snd_inrMultiIndex (d : β →₀ ℕ) : (Finsupp.sumFinsuppEquivProdFinsupp (inrMultiIndex (σ := σ) d)).2 = d := by
  simp [inrMultiIndex]

theorem inrMultiIndex_inr (d : β →₀ ℕ) (b : β) : inrMultiIndex (σ := σ) d (Sum.inr b) = d b := by
  simp [inrMultiIndex, Finsupp.sumFinsuppEquivProdFinsupp_symm_inr]

theorem coeff_inrMultiIndex_compExpand {τ₁ : K → MvPowerSeries σ K} (h₁ : IsDeformation τ₁) (τ₂ : K → MvPowerSeries β K) (f : K)
    (d : β →₀ ℕ) : coeff (inrMultiIndex d) (compExpand τ₁ τ₂ f) = coeff d (τ₂ f) := by
  rw [coeff_compExpand, fst_inrMultiIndex, snd_inrMultiIndex, coeff_zero_eq_constantCoeff_apply, h₁]

theorem coeff_zero_compExpand {τ₁ : K → MvPowerSeries σ K} (h₁ : IsDeformation τ₁) {τ₂ : K → MvPowerSeries β K} (h₂ : IsDeformation τ₂)
    (f : K) : coeff 0 (compExpand τ₁ τ₂ f) = f := by
  rw [coeff_compExpand, sumFinsuppEquivProdFinsupp_zero, coeff_zero_eq_constantCoeff_apply, h₁, coeff_zero_eq_constantCoeff_apply, h₂]

theorem compExpand_one (τ₁ : SeriesAlgHom k K σ) (τ₂ : SeriesAlgHom k K β) : compExpand τ₁ τ₂ 1 = 1 := by
  classical
  ext D
  rw [coeff_compExpand, map_one, coeff_one]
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

theorem hasCoeffsIn_C_inv_mul_compExpand {z : Subalgebra k K} (τ₁ : SeriesAlgHom k K σ) (τ₂ : SeriesAlgHom k K β) (hk₁ : PreservesCoeffs τ₁ (z : Set K))
    (hk₂ : PreservesCoeffs τ₂ (z : Set K)) {n : K} (hn : n ≠ 0) (hs₁ : MapsToUnitMultiple (z : Set K) τ₁ n)
    (hs₂ : MapsToUnitMultiple (z : Set K) τ₂ n) {a : K} (ha : a ∈ z) :
    HasCoeffsIn (z : Set K) (C n⁻¹ * compExpand τ₁ τ₂ (n * a)) := by
  intro D
  rw [coeff_C_mul, coeff_compExpand]
  obtain ⟨U₂, hU₂, -, he₂⟩ := hs₂
  obtain ⟨U₁, hU₁, -, he₁⟩ := hs₁
  rw [map_mul, he₂, mul_assoc, coeff_C_mul, map_mul, he₁, mul_assoc, coeff_C_mul, ← mul_assoc,
    inv_mul_cancel₀ hn, one_mul]
  exact PairScaling.hasCoeffsIn_mul hU₁ (hk₁ _ (PairScaling.hasCoeffsIn_mul hU₂ (hk₂ a ha) _)) _

theorem coeff_zero_C_inv_mul_compExpand (τ₁ : SeriesAlgHom k K σ) (τ₂ : SeriesAlgHom k K β) (h₁ : IsDeformation τ₁) (h₂ : IsDeformation τ₂) {n : K} (hn : n ≠ 0)
    (a : K) : coeff 0 (C n⁻¹ * compExpand τ₁ τ₂ (n * a)) = a := by
  rw [coeff_C_mul, coeff_zero_compExpand h₁ h₂, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

theorem mul_mul_constantPart_sub_eq (G Y : MvPowerSeries (σ ⊕ β) K) :
    (G * Y) * constantPartInAddedVars G - G * constantPartInAddedVars (G * Y) = G * constantPartInAddedVars G * (Y - constantPartInAddedVars Y) := by
  simp only [AddedVariables.constantPartInAddedVars_eq_inrDegreeZeroPart, AddedVariables.inrDegreeZeroPart_mul]
  ring

theorem hasUnitCoeff_mul {z : Subalgebra k K} [IsLocalRing z] {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F)
    (hG : HasCoeffsIn (z : Set K) G) (hFu : HasUnitCoeff z F) (hGu : HasUnitCoeff z G) : HasUnitCoeff z (F * G) := by
  have hFG : HasCoeffsIn (z : Set K) (F * G) := PairScaling.hasCoeffsIn_mul hF hG
  rw [AddedVariables.hasUnitCoeff_iff_map_residue_ne_zero z _ hF] at hFu
  rw [AddedVariables.hasUnitCoeff_iff_map_residue_ne_zero z _ hG] at hGu
  rw [AddedVariables.hasUnitCoeff_iff_map_residue_ne_zero z _ hFG]
  have e : AddedVariables.liftCoeffs z (F * G) hFG = AddedVariables.liftCoeffs z F hF * AddedVariables.liftCoeffs z G hG :=
    AddedVariables.liftCoeffs_eq_of_map_eq z _ hFG _ (by rw [map_mul, AddedVariables.map_liftCoeffs, AddedVariables.map_liftCoeffs])
  rw [e, map_mul]
  exact mul_ne_zero hFu hGu

end
end Desingularization.SemistableReduction.BallFamilies.BallSubstitutions
