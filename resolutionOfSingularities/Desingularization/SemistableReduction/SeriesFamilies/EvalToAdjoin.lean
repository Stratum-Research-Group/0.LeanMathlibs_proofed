import Desingularization.SemistableReduction.SeriesFamilies.AdjoinImageAndVariables
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.CarrierBaseChange
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ : Type}
  (A : Subalgebra k K) (B : Subalgebra k (MvPowerSeries σ K)) (hB : ∀ b ∈ B, HasCoeffsIn (A : Set K) b)
  (φ : A →ₐ[k] K') (A' : Subalgebra k K')

lemma hasCoeffsIn_of_mem_adjoinImageAndVariables (hφ : ∀ a, φ a ∈ A') (ψ : K' →ₐ[k] MvPowerSeries σ K') (hψ : ∀ a : A', HasCoeffsIn (A' : Set K') (ψ a)) :
    ∀ b ∈ adjoinImageAndVariables A B hB φ A' ψ, HasCoeffsIn (A' : Set K') b := by
  have hle : adjoinImageAndVariables A B hB φ A' ψ ≤ coeffSubalgebra A' := by
    apply Algebra.adjoin_le
    rintro y ((⟨b, rfl⟩ | ⟨a, rfl⟩) | ⟨i, rfl⟩)
    · intro d
      rw [coeff_mapCoeffs]
      exact hφ _
    · exact hψ a
    · classical
      intro d
      show coeff d (X i) ∈ A'
      rw [coeff_X]
      split_ifs
      · exact A'.one_mem
      · exact A'.zero_mem
  exact fun b hb => hle hb

lemma isStructureMapVia_evalToAdjoin (hφ : ∀ a, φ a ∈ A') (ψ : K' →ₐ[k] MvPowerSeries σ K') (hψ : ∀ a : A', HasCoeffsIn (A' : Set K') (ψ a)) :
    IsStructureMapVia (⇑ψ) A' (adjoinImageAndVariables A B hB φ A' ψ) (evalToAdjoin A B hB φ A' ψ) :=
  ⟨hasCoeffsIn_of_mem_adjoinImageAndVariables A B hB φ A' hφ ψ hψ, evalToAdjoin_X A B hB φ A' ψ, evalToAdjoin_C A B hB φ A' ψ⟩

def restrictCodomain (hφ : ∀ a, φ a ∈ A') : A →+* A' := φ.toRingHom.codRestrict A' hφ

lemma mapCoeffsToAdjoin_comp_eq (hφ : ∀ a, φ a ∈ A') (ψ : K' →ₐ[k] MvPowerSeries σ K') (s : MvPolynomial σ A →+* B)
    (hsC : ∀ a : A, mapCoeffs A B hB φ (s (MvPolynomial.C a)) = ψ (φ a))
    (hsX : ∀ i, mapCoeffs A B hB φ (s (MvPolynomial.X i)) = X i) :
    (mapCoeffsToAdjoin A B hB φ A' ψ).comp s = (evalToAdjoin A B hB φ A' ψ).comp (MvPolynomial.map (restrictCodomain A φ A' hφ)) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    apply Subtype.ext
    simp only [RingHom.comp_apply, MvPolynomial.map_C, coe_mapCoeffsToAdjoin, evalToAdjoin_C, hsC]
    rfl
  · intro i
    apply Subtype.ext
    simp only [RingHom.comp_apply, MvPolynomial.map_X, coe_mapCoeffsToAdjoin, evalToAdjoin_X, hsX]

theorem adjoinImageAndVariables_le_fractionSubalgebra (ψ₁ ψ₂ : K' →ₐ[k] MvPowerSeries σ K') {ι : Type} (v : ι → K')
    (hid₁ : ∀ f, constantCoeff (ψ₁ f) = f) (hid₂ : ∀ f, constantCoeff (ψ₂ f) = f)
    (hA' : ∀ x : K', ∃ a ∈ A', ∃ b ∈ A', b ≠ 0 ∧ x = a / b)
    (hφ₁ : ∀ a, ∃ b : B, ψ₁ (φ a) = mapCoeffs A B hB φ b) (hv : ∀ a, ψ₁ (v a) = ψ₂ (v a))
    (htop : IntermediateField.adjoin k (Set.range φ ∪ Set.range v) = ⊤) :
    adjoinImageAndVariables A B hB φ A' ψ₁ ≤ fractionSubalgebra (adjoinImageAndVariables A B hB φ A' ψ₂) := by
  have hall : ∀ f, ψ₁ f ∈ fractionSubalgebra (adjoinImageAndVariables A B hB φ A' ψ₂) := by
    apply forall_mem_fractionSubalgebra_of_adjoin_eq_top _ ψ₁ (fun f hf h0 => hf (by rw [← hid₁ f, h0, map_zero])) _ _ htop
    rintro f (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · obtain ⟨b, hb⟩ := hφ₁ a
      rw [hb]
      exact le_fractionSubalgebra _ (mapCoeffs_mem_adjoinImageAndVariables A B hB φ A' ψ₂ b)
    · obtain ⟨n, hn, d, hd, hd0, e⟩ := hA' (v a)
      refine ⟨ψ₂ n, apply_mem_adjoinImageAndVariables A B hB φ A' ψ₂ ⟨n, hn⟩, ψ₂ d, apply_mem_adjoinImageAndVariables A B hB φ A' ψ₂ ⟨d, hd⟩,
        fun h0 => hd0 (by rw [← hid₂ d, h0, map_zero]), ?_⟩
      rw [hv, ← map_mul, e, mul_div_cancel₀ _ hd0]
  apply Algebra.adjoin_le
  rintro y ((⟨b, rfl⟩ | ⟨a, rfl⟩) | ⟨i, rfl⟩)
  · exact le_fractionSubalgebra _ (mapCoeffs_mem_adjoinImageAndVariables A B hB φ A' ψ₂ b)
  · exact hall a
  · exact le_fractionSubalgebra _ (X_mem_adjoinImageAndVariables A B hB φ A' ψ₂ i)

theorem affineAwayFromUnitSection_evalToAdjoin (hφ : ∀ a, φ a ∈ A') (ψ : K' →ₐ[k] MvPowerSeries σ K') (s : MvPolynomial σ A →+* B)
    (hc : (mapCoeffsToAdjoin A B hB φ A' ψ).comp s = (evalToAdjoin A B hB φ A' ψ).comp (MvPolynomial.map (restrictCodomain A φ A' hφ)))
    (T : K) (T' : K') (hT : ∀ b : B, (b : MvPowerSeries σ K) = C T → mapCoeffs A B hB φ b = C T')
    (hres : ∀ q : Ideal B, q.IsPrime → (∀ b : B, (b : MvPowerSeries σ K) = C T → b ∈ q) → ∀ b : B,
      ∃ n d, s d ∉ q ∧ s d * b - s n ∈ q) :
    AffineAwayFromUnitSection T' A' (adjoinImageAndVariables A B hB φ A' ψ) (evalToAdjoin A B hB φ A' ψ) := by
  refine ⟨1, by simp, ?_⟩
  intro q hq _ hZ
  exact exists_mul_sub_mem_of_comp_eq_of_isGeneratedByImages s (evalToAdjoin A B hB φ A' ψ) (MvPolynomial.map (restrictCodomain A φ A' hφ)) (mapCoeffsToAdjoin A B hB φ A' ψ) hc
    (isGeneratedByImages_evalToAdjoin A B hB φ A' ψ) {b | (b : MvPowerSeries σ K) = C T} (fun q hq hz => hres q hq hz) q hq
    (fun b hb => hZ _ (by rw [coe_mapCoeffsToAdjoin]; exact hT b hb))

end
end Desingularization.SemistableReduction.BallFamilies.CarrierBaseChange
