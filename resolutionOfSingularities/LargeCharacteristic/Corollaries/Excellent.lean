import LargeCharacteristic.Corollaries.Basic
import LargeCharacteristic.Excellent.ResolutionExcellent

universe u

open CategoryTheory AlgebraicGeometry Topology

namespace LargeCharacteristic.Corollaries

theorem resolutionExcellentLargeCharacteristic_dense_support_finiteType (d : ℕ) :
    ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → p₀ ≤ p →
      ∀ X : Scheme.{u}, ExcellentHypotheses d X → ((p : ℕ) : Γ(X, ⊤)) = 0 →
        ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
          ResolutionConclusion J π U ∧
          Dense ((π ⁻¹ᵁ U : W.Opens) : Set W) ∧
          (J.support : Set X) = singularLocus X ∧
          (J.support : Set X) = (U : Set X)ᶜ ∧
          ∀ V : X.affineOpens, (J.ideal V).FG := by
  obtain ⟨p₀, hp₀⟩ := LargeCharacteristic.Excellent.resolutionExcellentLargeCharacteristic.{u} d
  refine ⟨p₀, fun p hp hle X hX hpX => ?_⟩
  obtain ⟨J, W, π, U, hC⟩ := hp₀ p hp hle hp X hX hpX
  have := corollaries_isLocallyNoetherian_of_isExcellentScheme hX.2.2.1
  exact ⟨J, W, π, U, corollaries_resolutionConclusion_extend hC⟩

theorem principalisationExcellentLargeCharacteristic_dense_support_finiteType (d : ℕ) :
    ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → p₀ ≤ p →
      ∀ X : Scheme.{u}, ExcellentHypotheses d X → ((p : ℕ) : Γ(X, ⊤)) = 0 →
        ∀ I : X.IdealSheafData, IsNonzeroAtGenericPoints I →
          ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
            PrincipalisationConclusion I J π U ∧
            Dense ((π ⁻¹ᵁ U : W.Opens) : Set W) ∧
            singularLocus X ⊆ (J.support : Set X) ∧
            ∀ V : X.affineOpens, (J.ideal V).FG := by
  obtain ⟨p₀, hp₀⟩ := LargeCharacteristic.Excellent.principalisationExcellentLargeCharacteristic.{u} d
  refine ⟨p₀, fun p hp hle X hX hpX I hI => ?_⟩
  obtain ⟨J, W, π, U, hC⟩ := hp₀ p hp hle hp X hX hpX I hI
  have := corollaries_isLocallyNoetherian_of_isExcellentScheme hX.2.2.1
  exact ⟨J, W, π, U, corollaries_principalisationConclusion_extend hC⟩

end LargeCharacteristic.Corollaries
