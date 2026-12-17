import LargeCharacteristic.Corollaries.MixedStatement
import LargeCharacteristic.Mixed.ResolutionMixed

universe u

open CategoryTheory AlgebraicGeometry Topology

namespace LargeCharacteristic.Corollaries

theorem principalisationMixedCharacteristic_dense_finiteType (d : ℕ) :
    ∃ p₀ : ℕ, ∀ X : Scheme.{u}, ExcellentHypotheses d X → ResidueCharacteristicsZeroOrAtLeast p₀ X →
      ∀ I : X.IdealSheafData, IsNonzeroAtGenericPoints I →
        ∃ (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
          MixedPrincipalisationConclusion I π U ∧
          Dense ((π ⁻¹ᵁ U : W.Opens) : Set W) ∧
          ∃ (J₁ : X.IdealSheafData) (W₁ : Scheme.{u}) (π₁ : W₁ ⟶ X) (J₂ : W₁.IdealSheafData)
            (π₂ : W ⟶ W₁), IsBlowUp J₁ π₁ ∧ (J₁.support : Set X) ⊆ (U : Set X)ᶜ ∧
              IsBlowUp J₂ π₂ ∧ (J₂.support : Set W₁) ⊆ ((π₁ ⁻¹ᵁ U : W₁.Opens) : Set W₁)ᶜ ∧
              π₂ ≫ π₁ = π ∧ (∀ V : X.affineOpens, (J₁.ideal V).FG) ∧
              ∀ V : W₁.affineOpens, (J₂.ideal V).FG :=
  principalisationMixed_dense_finiteType_of_principalisationMixed
    Mixed.principalisationMixedCharacteristic d

theorem resolutionMixedCharacteristic_dense_finiteType (d : ℕ) :
    ∃ p₀ : ℕ, ∀ X : Scheme.{u}, ExcellentHypotheses d X → ResidueCharacteristicsZeroOrAtLeast p₀ X →
      ∃ (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
        MixedResolutionConclusion π U ∧
        Dense ((π ⁻¹ᵁ U : W.Opens) : Set W) ∧
        ∃ (J₁ : X.IdealSheafData) (W₁ : Scheme.{u}) (π₁ : W₁ ⟶ X) (J₂ : W₁.IdealSheafData)
          (π₂ : W ⟶ W₁), IsBlowUp J₁ π₁ ∧ (J₁.support : Set X) ⊆ (U : Set X)ᶜ ∧
            IsBlowUp J₂ π₂ ∧ (J₂.support : Set W₁) ⊆ ((π₁ ⁻¹ᵁ U : W₁.Opens) : Set W₁)ᶜ ∧
            π₂ ≫ π₁ = π ∧ (∀ V : X.affineOpens, (J₁.ideal V).FG) ∧
            ∀ V : W₁.affineOpens, (J₂.ideal V).FG :=
  resolutionMixed_dense_finiteType_of_resolutionMixed Mixed.resolutionMixedCharacteristic d

end LargeCharacteristic.Corollaries

