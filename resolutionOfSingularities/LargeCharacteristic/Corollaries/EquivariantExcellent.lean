import LargeCharacteristic.Corollaries.Basic
import LargeCharacteristic.EquivariantExcellent.Principalisation

universe u

open CategoryTheory AlgebraicGeometry Topology

namespace LargeCharacteristic.Corollaries

theorem equivariantPrincipalisationExcellentLargeCharacteristic_dense_support_finiteType (d : ℕ) :
    ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → p₀ ≤ p →
      ∀ X : Scheme.{u}, ExcellentHypotheses d X → ((p : ℕ) : Γ(X, ⊤)) = 0 →
        ∀ I : X.IdealSheafData, IsNonzeroAtGenericPoints I →
          ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
            PrincipalisationConclusion I J π U ∧ ExcellentEquivarianceConclusion I J π ∧
            Dense ((π ⁻¹ᵁ U : W.Opens) : Set W) ∧
            singularLocus X ⊆ (J.support : Set X) ∧
            ∀ V : X.affineOpens, (J.ideal V).FG := by
  obtain ⟨p₀, hp₀⟩ :=
    LargeCharacteristic.equivariantPrincipalisationExcellentLargeCharacteristic.{u} d
  refine ⟨p₀, fun p hp hle X hX hpX I hI => ?_⟩
  obtain ⟨J, W, π, U, hC, hE⟩ := hp₀ p hp hle hp X hX hpX I hI
  have := corollaries_isLocallyNoetherian_of_isExcellentScheme hX.2.2.1
  obtain ⟨-, h1, h2, h3⟩ := corollaries_principalisationConclusion_extend hC
  exact ⟨J, W, π, U, hC, hE, h1, h2, h3⟩

theorem equivariantPrincipalisationExcellentRational_dense_support_finiteType (d : ℕ) :
    ∀ X : Scheme.{u}, ExcellentHypotheses d X → RationalsInGlobalSections X →
      ∀ I : X.IdealSheafData, IsNonzeroAtGenericPoints I →
        ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
          PrincipalisationConclusion I J π U ∧ ExcellentEquivarianceConclusion I J π ∧
          Dense ((π ⁻¹ᵁ U : W.Opens) : Set W) ∧
          singularLocus X ⊆ (J.support : Set X) ∧
          ∀ V : X.affineOpens, (J.ideal V).FG := by
  intro X hX hQ I hI
  obtain ⟨J, W, π, U, hC, hE⟩ :=
    LargeCharacteristic.equivariantPrincipalisationExcellentRational.{u} d X hX hQ I hI
  have := corollaries_isLocallyNoetherian_of_isExcellentScheme hX.2.2.1
  obtain ⟨-, h1, h2, h3⟩ := corollaries_principalisationConclusion_extend hC
  exact ⟨J, W, π, U, hC, hE, h1, h2, h3⟩

end LargeCharacteristic.Corollaries
