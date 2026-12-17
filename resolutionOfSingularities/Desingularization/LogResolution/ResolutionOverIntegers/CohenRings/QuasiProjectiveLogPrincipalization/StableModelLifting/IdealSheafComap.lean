import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ExtensionFields.LogRegularTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.ExtensionFieldTransport
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldEquivalence Set
universe u

section
variable {k K : Type u} [CommRing k] [IsNoetherianRing k]
  [Field K] [Algebra k K] [FaithfulSMul k K]

theorem dominates_trans {R2 R1 R0 : Subalgebra k K} (h1 : Dominates R2 R1) (h0 : Dominates R1 R0) : Dominates R2 R0 :=
  ⟨h0.1.trans h1.1, h0.2.trans h1.2⟩

theorem inv_mem_of_dominates {O R₂ : Subalgebra k K} (hd : Dominates O R₂) {b : K} (hb : b ∈ R₂) (hb0 : b ≠ 0)
    (hbi : b⁻¹ ∈ O) : b⁻¹ ∈ R₂ :=
  (NormalizedBlowupProperties.isUnitIn_of_dominates hd hb ⟨hd.1 hb, hb0, hbi⟩).2.2

theorem le_of_dominates_of_mem_blowup_charts {R₀ R₁ R₂ O : Subalgebra k K} {S : Set K} {j₁ j₂ : K} (hj₁ : j₁ ∈ S) (hj₂ : j₂ ∈ S)
    (hj₁0 : j₁ ≠ 0) (hj₂0 : j₂ ≠ 0)
    (h₁ : R₁ ∈ spec (ToricExtension.normalization (Algebra.adjoin k ((R₀ : Set K) ∪ (fun f => f / j₁) '' S))))
    (h₂ : R₂ ∈ spec (ToricExtension.normalization (Algebra.adjoin k ((R₀ : Set K) ∪ (fun f => f / j₂) '' S))))
    (hd₂ : Dominates R₂ R₀) (hO₁ : Dominates O R₁) (hO₂ : Dominates O R₂) : R₁ ≤ R₂ := by
  have hR₂n : IsNormal R₂ := NormalizedBlowupProperties.isNormal_of_mem_spec (NormalizedBlowupProperties.isNormal_normalization (chartAxioms_of_isNoetherianRing k) _) h₂
  have hC₁ : ∀ j, Algebra.adjoin k ((R₀ : Set K) ∪ (fun f => f / j) '' S) ≤
      ToricExtension.normalization (Algebra.adjoin k ((R₀ : Set K) ∪ (fun f => f / j) '' S)) := fun _ => NormalizedBlowupProperties.le_normalization _
  have hmem : ∀ {R : Subalgebra k K} {j : K},
      R ∈ spec (ToricExtension.normalization (Algebra.adjoin k ((R₀ : Set K) ∪ (fun f => f / j) '' S))) →
      ∀ f ∈ S, f / j ∈ R := fun {R j} h f hf =>
    NormalizedBlowupProperties.le_of_mem_spec h (hC₁ j (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)))
  have hu : (j₁ / j₂)⁻¹ ∈ R₂ := by
    refine inv_mem_of_dominates hO₂ (hmem h₂ j₁ hj₁) (div_ne_zero hj₁0 hj₂0) ?_
    rw [inv_div]; exact hO₁.1 (hmem h₁ j₂ hj₂)
  have hA : ToricExtension.normalization (Algebra.adjoin k ((R₀ : Set K) ∪ (fun f => f / j₁) '' S)) ≤ R₂ := by
    refine NormalizedBlowupProperties.normalization_le (chartAxioms_of_isNoetherianRing k) ?_ hR₂n
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨f, hf, rfl⟩)
    · exact hd₂.1 hx
    · have e : f / j₁ = f / j₂ * (j₁ / j₂)⁻¹ := by field_simp
      show f / j₁ ∈ R₂
      rw [e]; exact mul_mem (hmem h₂ f hf) hu
  obtain ⟨p, -, rfl⟩ := h₁
  unfold localizationAt
  rw [Algebra.adjoin_le_iff]
  rintro x (hx | ⟨b, hbp, rfl⟩)
  · exact hA hx
  · by_cases hb0 : (b : K) = 0
    · rw [hb0, inv_zero]; exact zero_mem _
    · refine inv_mem_of_dominates hO₂ (hA b.2) hb0 (hO₁.1 ?_)
      exact Algebra.subset_adjoin (Or.inr ⟨b, hbp, rfl⟩)

theorem eq_of_isCentredAt_of_mem_normalizedBlowup {W : PointSpace k K} (hW : IsNormalVariety W) (J : IdealSheaf k K) {w : LocalSeminorm k K} {R₁ R₂ : Subalgebra k K}
    (h₁ : R₁ ∈ normalizedBlowup W J) (h₂ : R₂ ∈ normalizedBlowup W J) (c₁ : w.IsCentredAt R₁) (c₂ : w.IsCentredAt R₂) : R₁ = R₂ := by
  obtain ⟨O, hOv, hOd⟩ := (valuativePointProperties k (integralClosureProperties_of_chartAxioms k (chartAxioms_of_isNoetherianRing k))).cen_val w
  have hO₁ := hOd R₁ c₁
  have hO₂ := hOd R₂ c₂
  obtain ⟨R₀, h0, j₁, hj₁, hj₁0, A₁, rfl, hs₁, hd₁⟩ := h₁
  obtain ⟨R₀', h0', j₂, hj₂, hj₂0, A₂, rfl, hs₂, hd₂⟩ := h₂
  have e0 : R₀ = R₀' := hW.2 R₀ h0 R₀' h0' O hOv (dominates_trans hO₁ hd₁) (dominates_trans hO₂ hd₂)
  subst e0
  exact le_antisymm (le_of_dominates_of_mem_blowup_charts hj₁ hj₂ hj₁0 hj₂0 hs₁ hs₂ hd₂ hO₁ hO₂)
    (le_of_dominates_of_mem_blowup_charts hj₂ hj₁ hj₂0 hj₁0 hs₂ hs₁ hd₁ hO₂ hO₁)

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

def comapIdealSheaf (J' : IdealSheaf k K') : IdealSheaf k K := fun R => algebraMap K K' ⁻¹' J' (mapToExtensionField (K' := K') R)

theorem mapIdealSheaf_comapIdealSheaf (hb : Function.Bijective (algebraMap K K')) (J' : IdealSheaf k K') : mapIdealSheaf (comapIdealSheaf (K := K) J') = J' := by
  funext R'
  unfold mapIdealSheaf comapIdealSheaf
  rw [mapToExtensionField_comapBase hb.2, Set.image_preimage_eq _ hb.2]

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.ExtensionFieldTransport
