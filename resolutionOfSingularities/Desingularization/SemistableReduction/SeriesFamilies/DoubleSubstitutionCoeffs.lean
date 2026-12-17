import Desingularization.SemistableReduction.SeriesFamilies.IdealNormValuationBounds
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.BallSubstitutions
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BallFamilies

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem exists_hasCoeffsIn_constantCoeff_one_mul_eq {z : Subalgebra k K} (τ : SeriesAlgHom k K σ) (hk : PreservesCoeffs τ (z : Set K)) {n : K} (hn : n ≠ 0)
    (hs : MapsToUnitMultiple (z : Set K) τ n) {a : K} (ha : a ∈ z) : ∃ U : MvPowerSeries σ K, HasCoeffsIn (z : Set K) U ∧
      constantCoeff U = 1 ∧ C n⁻¹ * τ (n * a) = U * τ a ∧ HasCoeffsIn (z : Set K) (C n⁻¹ * τ (n * a)) := by
  obtain ⟨U, hU, hU1, he⟩ := hs
  have e : C n⁻¹ * τ (n * a) = U * τ a := by
    rw [map_mul, he, ← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]
  exact ⟨U, hU, hU1, e, e ▸ PairScaling.hasCoeffsIn_mul hU (hk a ha)⟩

theorem coeff_subst_subst_eq_mul_nonUnit (hSA : CoeffSpanProperties k) (hb : BirationalAlgebra.SubalgebraSpectrumProperties k) {z : Subalgebra k K} (hz : BirationalAlgebra.IsLocalSubalgebra z) {N M N₀ : ℕ}
    (c' : Fin N → MvPowerSeries (Fin M) K) (c₁ : Fin M → MvPowerSeries (Fin N₀) K) (hc' : HasZeroConstantCoeffIn (z : Set K) c')
    (hc₁ : HasZeroConstantCoeffIn (z : Set K) c₁) {F : MvPowerSeries (Fin N) K} {g : K} (hg0 : g ≠ 0)
    (hF : HasCoeffsIn (z : Set K) (C g⁻¹ * F)) (hno : ∀ d, d ≠ 0 → ¬ Desingularization.LogRegularModels.IsUnitIn z (coeff d (C g⁻¹ * F))) :
    ∀ d, d ≠ 0 → ∃ x ∈ Desingularization.LogRegularModels.nonUnits z, coeff d (subst c₁ (subst c' F)) = g * x := by
  classical
  set κ := constantCoeff (C g⁻¹ * F)
  set Φ := C g⁻¹ * F - C κ with hΦdef
  have hΦ : HasCoeffsIn (Desingularization.LogRegularModels.nonUnits z) Φ := by
    intro d
    by_cases hd : d = 0
    · subst hd
      rw [hΦdef, map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_C, sub_self]
      exact PolynomialsOnBoxes.zero_mem_nonunits z
    · rw [hΦdef, map_sub, coeff_C, if_neg hd, sub_zero]
      exact ⟨hF d, hno d hd⟩
  have hspan : Desingularization.LogRegularModels.spanIn z (Desingularization.LogRegularModels.nonUnits z) = Desingularization.LogRegularModels.nonUnits z := hb.nonU_add hz
  have ha' : HasSubst c' := hasSubst_of_constantCoeff_zero (fun a => (hc' a).2)
  have ha₁ : HasSubst c₁ := hasSubst_of_constantCoeff_zero (fun a => (hc₁ a).2)
  have h1 : HasCoeffsIn (Desingularization.LogRegularModels.nonUnits z) (subst c₁ (subst c' Φ)) := by
    have h0 : HasCoeffsIn (Desingularization.LogRegularModels.spanIn z (Desingularization.LogRegularModels.nonUnits z)) Φ := by rw [hspan]; exact hΦ
    have := hSA.coefIn_subst hc₁ (hSA.coefIn_subst hc' h0)
    rwa [hspan] at this
  have e : subst c₁ (subst c' Φ) = C g⁻¹ * subst c₁ (subst c' F) - C κ := by
    rw [hΦdef, subst_sub ha', subst_mul ha', subst_C, subst_C, subst_sub ha₁, subst_mul ha₁, subst_C, subst_C]
  intro d hd
  have hx := h1 d
  rw [e, map_sub, coeff_C_mul, coeff_C, if_neg hd, sub_zero] at hx
  exact ⟨_, hx, by rw [← mul_assoc, mul_inv_cancel₀ hg0, one_mul]⟩

end
end Desingularization.SemistableReduction.BallFamilies.BallSubstitutions
