import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FractionIntermediateField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.RadiusPowers
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {s : ℕ}

theorem exists_mvPolynomial_of_mem_adjoin (i : K →ₐ[k] K') (v : Fin s → K') (R₀ : Subalgebra vk.integer K) :
    ∀ g ∈ Algebra.adjoin vk.integer (i '' (R₀ : Set K) ∪ Set.range v), ∃ P : MvPolynomial (Fin s) K,
      (∀ d, P.coeff d ∈ R₀) ∧ g = MvPolynomial.eval₂ (i : K →+* K') v P := by
  intro g hg
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨r, hr, rfl⟩ | ⟨a, rfl⟩
    · refine ⟨MvPolynomial.C r, fun d => ?_, by rw [MvPolynomial.eval₂_C]; rfl⟩
      rw [MvPolynomial.coeff_C]; split_ifs
      · exact hr
      · exact R₀.zero_mem
    · refine ⟨MvPolynomial.X a, fun d => ?_, by rw [MvPolynomial.eval₂_X]⟩
      rw [MvPolynomial.coeff_X]; split_ifs
      · exact R₀.one_mem
      · exact R₀.zero_mem
  | algebraMap r =>
    refine ⟨MvPolynomial.C (algebraMap k K r), fun d => ?_, ?_⟩
    · rw [MvPolynomial.coeff_C]; split_ifs
      · exact R₀.algebraMap_mem r
      · exact R₀.zero_mem
    · rw [MvPolynomial.eval₂_C]; exact (i.commutes r).symm
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P + Q, fun d => by rw [MvPolynomial.coeff_add_apply]; exact R₀.add_mem (hP d) (hQ d),
      by rw [MvPolynomial.eval₂_add]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P * Q, fun d => by
      rw [MvPolynomial.coeff_mul]
      exact R₀.sum_mem fun x _ => R₀.mul_mem (hP _) (hQ _), by rw [MvPolynomial.eval₂_mul]⟩

theorem toFun_eval₂_le {η' : SeminormPoint vk K'} (hw : η'.R = ⊤) (i : K →ₐ[k] K') (v : Fin s → K') (P : MvPolynomial (Fin s) K)
    (t : ℝ) (ht : 0 ≤ t) (h : ∀ d, η'.v (i (P.coeff d)) * radiusPow (fun a => η'.v (v a)) d ≤ t) :
    η'.v (MvPolynomial.eval₂ (i : K →+* K') v P) ≤ t := by
  rw [MvPolynomial.eval₂_eq]
  refine toFun_sum_le_of_forall_le hw _ _ t ht fun d _ => ?_
  rw [toFun_mul_of_support_eq_top hw, toFun_prod_of_support_eq_top hw]
  simp only [toFun_pow_of_support_eq_top hw]
  exact h d

theorem isFractionSubalgebra_adjoin {i : K →ₐ[k] K'} {v : Fin s → K'} (hV : IsPurelyTranscendentalBy i v) {S : Subalgebra vk.integer K} (hS : IsFractionSubalgebra S) :
    IsFractionSubalgebra (Algebra.adjoin vk.integer (i '' (S : Set K) ∪ Set.range v)) := by
  set S' := Algebra.adjoin vk.integer (i '' (S : Set K) ∪ Set.range v)
  have hin : ∀ y ∈ S', y ∈ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.fractionIntermediateField S' := fun y hy => ⟨y, hy, 1, S'.one_mem, one_ne_zero, by rw [div_one]⟩
  have hle : IntermediateField.adjoin k (Set.range i ∪ Set.range v) ≤ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.fractionIntermediateField S' := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y (⟨x, rfl⟩ | ⟨b, rfl⟩)
    · obtain ⟨a, ha, c, hc, -, rfl⟩ := hS x
      rw [map_div₀]
      exact div_mem (hin _ (Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)))
        (hin _ (Algebra.subset_adjoin (Or.inl ⟨c, hc, rfl⟩)))
    · exact hin _ (Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩))
  rw [hV.2] at hle
  intro x
  exact hle (IntermediateField.mem_top (x := x))

theorem algHom_ext_of_isPurelyTranscendentalBy {A : Type u} [CommRing A] [Algebra k A] {i : K →ₐ[k] K'} {v : Fin s → K'} (hV : IsPurelyTranscendentalBy i v)
    (φ ψ : K' →ₐ[k] A) (h1 : ∀ f, φ (i f) = ψ (i f)) (h2 : ∀ b, φ (v b) = ψ (v b)) : φ = ψ := by
  let S : Subalgebra k K' := AlgHom.equalizer φ ψ
  let F : IntermediateField k K' := S.toIntermediateField fun y hy => by
    change φ y⁻¹ = ψ y⁻¹
    have hy' : φ y = ψ y := hy
    by_cases h0 : y = 0
    · rw [h0, inv_zero, map_zero, map_zero]
    have e1 : φ y * φ y⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
    have e2 : ψ y * ψ y⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
    calc φ y⁻¹ = φ y⁻¹ * (ψ y * ψ y⁻¹) := by rw [e2, mul_one]
      _ = (φ y * φ y⁻¹) * ψ y⁻¹ := by rw [← hy']; ring
      _ = ψ y⁻¹ := by rw [e1, one_mul]
  have hle : IntermediateField.adjoin k (Set.range i ∪ Set.range v) ≤ F := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y (⟨f, rfl⟩ | ⟨b, rfl⟩)
    · exact h1 f
    · exact h2 b
  rw [hV.2] at hle
  ext x
  exact hle (IntermediateField.mem_top (x := x))

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne
