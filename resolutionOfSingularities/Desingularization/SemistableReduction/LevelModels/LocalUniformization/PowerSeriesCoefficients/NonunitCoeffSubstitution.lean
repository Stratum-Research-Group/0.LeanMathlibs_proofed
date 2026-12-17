import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.IdealNormGenerators
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.BallPresentationGenerators
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.BallFamilies

universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

theorem exists_unit_mul_of_scalesByUnit {z : Subalgebra vk.integer K} (τ : PowerSeriesHom vk K σ) (hk : MapsCoeffsInto τ (z : Set K)) {n : K} (hn : n ≠ 0)
    (hs : ScalesByUnit (z : Set K) τ n) {a : K} (ha : a ∈ z) : ∃ U : MvPowerSeries σ K, HasCoeffsIn (z : Set K) U ∧
      constantCoeff U = 1 ∧ C n⁻¹ * τ (n * a) = U * τ a ∧ HasCoeffsIn (z : Set K) (C n⁻¹ * τ (n * a)) := by
  obtain ⟨U, hU, hU1, he⟩ := hs
  have e : C n⁻¹ * τ (n * a) = U * τ a := by
    rw [map_mul, he, ← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]
  exact ⟨U, hU, hU1, e, e ▸ HomogenizationCoeffs.hasCoeffsIn_mul hU (hk a ha)⟩

theorem exists_mul_nonunit_coeff_subst (hSA : CoeffSpanProperties vk) (hb : CommutativeAlgebra.SpecLocalizationProperties vk) {z : Subalgebra vk.integer K} (hz : CommutativeAlgebra.IsLocalSubalgebra z) {N M N₀ : ℕ}
    (c' : Fin N → MvPowerSeries (Fin M) K) (c₁ : Fin M → MvPowerSeries (Fin N₀) K) (hc' : HasCoeffsInWithoutConstant (z : Set K) c')
    (hc₁ : HasCoeffsInWithoutConstant (z : Set K) c₁) {F : MvPowerSeries (Fin N) K} {g : K} (hg0 : g ≠ 0)
    (hF : HasCoeffsIn (z : Set K) (C g⁻¹ * F)) (hno : ∀ d, d ≠ 0 → ¬ IsUnitIn z (coeff d (C g⁻¹ * F))) :
    ∀ d, d ≠ 0 → ∃ x ∈ nonunitsIn z, coeff d (subst c₁ (subst c' F)) = g * x := by
  classical
  set κ := constantCoeff (C g⁻¹ * F)
  set Φ := C g⁻¹ * F - C κ with hΦdef
  have hΦ : HasCoeffsIn (nonunitsIn z) Φ := by
    intro d
    by_cases hd : d = 0
    · subst hd
      rw [hΦdef, map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_C, sub_self]
      exact PairMonomials.zero_mem_nonunitsIn z
    · rw [hΦdef, map_sub, coeff_C, if_neg hd, sub_zero]
      exact ⟨hF d, hno d hd⟩
  have hspan : span z (nonunitsIn z) = nonunitsIn z := hb.nonU_add hz
  have ha' : HasSubst c' := hasSubst_of_constantCoeff_zero (fun a => (hc' a).2)
  have ha₁ : HasSubst c₁ := hasSubst_of_constantCoeff_zero (fun a => (hc₁ a).2)
  have h1 : HasCoeffsIn (nonunitsIn z) (subst c₁ (subst c' Φ)) := by
    have h0 : HasCoeffsIn (span z (nonunitsIn z)) Φ := by rw [hspan]; exact hΦ
    have := hSA.coefIn_subst hc₁ (hSA.coefIn_subst hc' h0)
    rwa [hspan] at this
  have e : subst c₁ (subst c' Φ) = C g⁻¹ * subst c₁ (subst c' F) - C κ := by
    rw [hΦdef, subst_sub ha', subst_mul ha', subst_C, subst_C, subst_sub ha₁, subst_mul ha₁, subst_C, subst_C]
  intro d hd
  have hx := h1 d
  rw [e, map_sub, coeff_C_mul, coeff_C, if_neg hd, sub_zero] at hx
  exact ⟨_, hx, by rw [← mul_assoc, mul_inv_cancel₀ hg0, one_mul]⟩

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.BallPresentationGenerators
