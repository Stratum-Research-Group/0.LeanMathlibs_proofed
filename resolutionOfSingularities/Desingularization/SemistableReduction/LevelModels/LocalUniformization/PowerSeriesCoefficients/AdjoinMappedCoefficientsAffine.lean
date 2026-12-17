import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.AdjoinMappedCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CarrierBaseChange
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ : Type}
  (A : Subalgebra vk.integer K) (B : Subalgebra vk.integer (MvPowerSeries σ K)) (hB : ∀ b ∈ B, HasCoeffsIn (A : Set K) b)
  (φ : A →ₐ[vk.integer] K') (A' : Subalgebra vk.integer K')

lemma hasCoeffsIn_of_mem_adjoinMapCoeffsAndVars (hφ : ∀ a, φ a ∈ A') (ψ : K' →ₐ[k] MvPowerSeries σ K') (hψ : ∀ a : A', HasCoeffsIn (A' : Set K') (ψ a)) :
    ∀ b ∈ adjoinMapCoeffsAndVars A B hB φ A' (ψ.restrictScalars vk.integer), HasCoeffsIn (A' : Set K') b := by
  have : adjoinMapCoeffsAndVars A B hB φ A' (ψ.restrictScalars vk.integer) ≤ coeffsIn A' := by
    apply Algebra.adjoin_le
    rintro y ((⟨b, rfl⟩ | ⟨a, rfl⟩) | ⟨i, rfl⟩)
    · intro d; rw [coeff_mapCoeffs]; exact hφ _
    · exact hψ a
    · classical
      intro d
      show coeff d (X i) ∈ A'
      rw [coeff_X]; split_ifs
      · exact A'.one_mem
      · exact A'.zero_mem
  exact fun b hb => this hb

lemma isStructureMapThrough_polynomialToAdjoin (hφ : ∀ a, φ a ∈ A') (ψ : K' →ₐ[k] MvPowerSeries σ K') (hψ : ∀ a : A', HasCoeffsIn (A' : Set K') (ψ a)) :
    IsStructureMapThrough (⇑ψ) A' (adjoinMapCoeffsAndVars A B hB φ A' (ψ.restrictScalars vk.integer)) (polynomialToAdjoin A B hB φ A' (ψ.restrictScalars vk.integer)) :=
  ⟨hasCoeffsIn_of_mem_adjoinMapCoeffsAndVars A B hB φ A' hφ ψ hψ, polynomialToAdjoin_X A B hB φ A' (ψ.restrictScalars vk.integer), polynomialToAdjoin_C A B hB φ A' (ψ.restrictScalars vk.integer)⟩

def codRestrictRingHom (hφ : ∀ a, φ a ∈ A') : A →+* A' := φ.toRingHom.codRestrict A' hφ

lemma mapCoeffsToAdjoin_comp_eq (hφ : ∀ a, φ a ∈ A') (ψ : K' →ₐ[k] MvPowerSeries σ K') (s : MvPolynomial σ A →+* B)
    (hsC : ∀ a : A, mapCoeffs A B hB φ (s (MvPolynomial.C a)) = ψ (φ a))
    (hsX : ∀ i, mapCoeffs A B hB φ (s (MvPolynomial.X i)) = X i) :
    (mapCoeffsToAdjoin A B hB φ A' (ψ.restrictScalars vk.integer)).comp s = (polynomialToAdjoin A B hB φ A' (ψ.restrictScalars vk.integer)).comp (MvPolynomial.map (codRestrictRingHom A φ A' hφ)) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    apply Subtype.ext
    simp only [RingHom.comp_apply, MvPolynomial.map_C, coe_mapCoeffsToAdjoin, polynomialToAdjoin_C, hsC]
    rfl
  · intro i
    apply Subtype.ext
    simp only [RingHom.comp_apply, MvPolynomial.map_X, coe_mapCoeffsToAdjoin, polynomialToAdjoin_X, hsX]

theorem adjoinMapCoeffsAndVars_le_fractionSubalgebra (ψ₁ ψ₂ : K' →ₐ[k] MvPowerSeries σ K') {ι : Type} (v : ι → K')
    (hid₁ : ∀ f, constantCoeff (ψ₁ f) = f) (hid₂ : ∀ f, constantCoeff (ψ₂ f) = f)
    (hA' : ∀ x : K', ∃ a ∈ A', ∃ b ∈ A', b ≠ 0 ∧ x = a / b)
    (hφ₁ : ∀ a, ∃ b : B, ψ₁ (φ a) = mapCoeffs A B hB φ b) (hv : ∀ a, ψ₁ (v a) = ψ₂ (v a))
    (htop : IntermediateField.adjoin k (Set.range φ ∪ Set.range v) = ⊤) :
    adjoinMapCoeffsAndVars A B hB φ A' (ψ₁.restrictScalars vk.integer) ≤ fractionSubalgebra (adjoinMapCoeffsAndVars A B hB φ A' (ψ₂.restrictScalars vk.integer)) := by
  have hall : ∀ f, ψ₁ f ∈ fractionSubalgebra (adjoinMapCoeffsAndVars A B hB φ A' (ψ₂.restrictScalars vk.integer)) := by
    apply mem_fractionSubalgebra_of_adjoin_eq_top _ ψ₁ (fun f hf h0 => hf (by rw [← hid₁ f, h0, map_zero])) _ _ htop
    rintro f (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · obtain ⟨b, hb⟩ := hφ₁ a
      rw [hb]; exact le_fractionSubalgebra _ (mapCoeffs_mem_adjoinMapCoeffsAndVars A B hB φ A' (ψ₂.restrictScalars vk.integer) b)
    · obtain ⟨n, hn, d, hd, hd0, e⟩ := hA' (v a)
      refine ⟨ψ₂ n, apply_mem_adjoinMapCoeffsAndVars A B hB φ A' (ψ₂.restrictScalars vk.integer) ⟨n, hn⟩, ψ₂ d, apply_mem_adjoinMapCoeffsAndVars A B hB φ A' (ψ₂.restrictScalars vk.integer) ⟨d, hd⟩,
        fun h0 => hd0 (by rw [← hid₂ d, h0, map_zero]), ?_⟩
      rw [hv, ← map_mul, e, mul_div_cancel₀ _ hd0]
  apply Algebra.adjoin_le
  rintro y ((⟨b, rfl⟩ | ⟨a, rfl⟩) | ⟨i, rfl⟩)
  · exact le_fractionSubalgebra _ (mapCoeffs_mem_adjoinMapCoeffsAndVars A B hB φ A' (ψ₂.restrictScalars vk.integer) b)
  · exact hall a
  · exact le_fractionSubalgebra _ (X_mem_adjoinMapCoeffsAndVars A B hB φ A' (ψ₂.restrictScalars vk.integer) i)

theorem isAffineAwayFromSeries_adjoinMapCoeffsAndVars (hφ : ∀ a, φ a ∈ A') (ψ : K' →ₐ[k] MvPowerSeries σ K') (s : MvPolynomial σ A →+* B)
    (hc : (mapCoeffsToAdjoin A B hB φ A' (ψ.restrictScalars vk.integer)).comp s = (polynomialToAdjoin A B hB φ A' (ψ.restrictScalars vk.integer)).comp (MvPolynomial.map (codRestrictRingHom A φ A' hφ)))
    (T : K) (T' : K') (hT : ∀ b : B, (b : MvPowerSeries σ K) = C T → mapCoeffs A B hB φ b = C T')
    (hres : ∀ q : Ideal B, q.IsPrime → (∀ b : B, (b : MvPowerSeries σ K) = C T → b ∈ q) → ∀ b : B,
      ∃ n d, s d ∉ q ∧ s d * b - s n ∈ q) :
    IsAffineAwayFromSeries T' A' (adjoinMapCoeffsAndVars A B hB φ A' (ψ.restrictScalars vk.integer)) (polynomialToAdjoin A B hB φ A' (ψ.restrictScalars vk.integer)) := by
  refine ⟨1, by simp, ?_⟩
  intro q hq _ hZ
  exact exists_mul_sub_mem_of_comp_eq s (polynomialToAdjoin A B hB φ A' (ψ.restrictScalars vk.integer)) (MvPolynomial.map (codRestrictRingHom A φ A' hφ)) (mapCoeffsToAdjoin A B hB φ A' (ψ.restrictScalars vk.integer)) hc
    (isGeneratedByMapCoeffsAndPolynomials_polynomialToAdjoin A B hB φ A' (ψ.restrictScalars vk.integer)) {b | (b : MvPowerSeries σ K) = C T} (fun q hq hz => hres q hq hz) q hq
    (fun b hb => hZ _ (by rw [coe_mapCoeffsToAdjoin]; exact hT b hb))

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CarrierBaseChange
