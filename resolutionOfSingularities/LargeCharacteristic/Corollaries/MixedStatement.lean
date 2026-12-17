import LargeCharacteristic.Corollaries.Basic

universe u

open CategoryTheory AlgebraicGeometry Topology

namespace LargeCharacteristic.Corollaries

theorem principalisationMixed_dense_finiteType_of_principalisationMixed
    (H : PrincipalisationMixedCharacteristic.{u}) (d : ℕ) :
    ∃ p₀ : ℕ, ∀ X : Scheme.{u}, ExcellentHypotheses d X → ResidueCharacteristicsZeroOrAtLeast p₀ X →
      ∀ I : X.IdealSheafData, IsNonzeroAtGenericPoints I →
        ∃ (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
          MixedPrincipalisationConclusion I π U ∧
          Dense ((π ⁻¹ᵁ U : W.Opens) : Set W) ∧
          ∃ (J₁ : X.IdealSheafData) (W₁ : Scheme.{u}) (π₁ : W₁ ⟶ X) (J₂ : W₁.IdealSheafData)
            (π₂ : W ⟶ W₁), IsBlowUp J₁ π₁ ∧ (J₁.support : Set X) ⊆ (U : Set X)ᶜ ∧
              IsBlowUp J₂ π₂ ∧ (J₂.support : Set W₁) ⊆ ((π₁ ⁻¹ᵁ U : W₁.Opens) : Set W₁)ᶜ ∧
              π₂ ≫ π₁ = π ∧ (∀ V : X.affineOpens, (J₁.ideal V).FG) ∧
              ∀ V : W₁.affineOpens, (J₂.ideal V).FG := by
  obtain ⟨p₀, hp₀⟩ := H d
  refine ⟨p₀, fun X hX hres I hI => ?_⟩
  obtain ⟨W, π, U, hC⟩ := hp₀ X hX hres I hI
  have := corollaries_isLocallyNoetherian_of_isExcellentScheme hX.2.2.1
  exact ⟨W, π, U, hC, corollaries_dense_of_complementIsStrictNormalCrossings hC.2.2.2.2.2.1,
    corollaries_isCompositeOfTwoBlowUps_finiteType hC.1⟩

theorem resolutionMixed_dense_finiteType_of_resolutionMixed
    (H : ResolutionMixedCharacteristic.{u}) (d : ℕ) :
    ∃ p₀ : ℕ, ∀ X : Scheme.{u}, ExcellentHypotheses d X → ResidueCharacteristicsZeroOrAtLeast p₀ X →
      ∃ (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
        MixedResolutionConclusion π U ∧
        Dense ((π ⁻¹ᵁ U : W.Opens) : Set W) ∧
        ∃ (J₁ : X.IdealSheafData) (W₁ : Scheme.{u}) (π₁ : W₁ ⟶ X) (J₂ : W₁.IdealSheafData)
            (π₂ : W ⟶ W₁), IsBlowUp J₁ π₁ ∧ (J₁.support : Set X) ⊆ (U : Set X)ᶜ ∧
              IsBlowUp J₂ π₂ ∧ (J₂.support : Set W₁) ⊆ ((π₁ ⁻¹ᵁ U : W₁.Opens) : Set W₁)ᶜ ∧
              π₂ ≫ π₁ = π ∧ (∀ V : X.affineOpens, (J₁.ideal V).FG) ∧
              ∀ V : W₁.affineOpens, (J₂.ideal V).FG := by
  obtain ⟨p₀, hp₀⟩ := H d
  refine ⟨p₀, fun X hX hres => ?_⟩
  obtain ⟨W, π, U, hC⟩ := hp₀ X hX hres
  have := corollaries_isLocallyNoetherian_of_isExcellentScheme hX.2.2.1
  exact ⟨W, π, U, hC, corollaries_dense_of_complementIsStrictNormalCrossings hC.2.2.2.2.2.2,
    corollaries_isCompositeOfTwoBlowUps_finiteType hC.1⟩

end LargeCharacteristic.Corollaries
