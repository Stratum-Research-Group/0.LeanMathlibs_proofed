import LargeCharacteristic.Corollaries.Basic
import LargeCharacteristic.Equivariant.Principalisation

universe u

open CategoryTheory AlgebraicGeometry Topology

namespace LargeCharacteristic.Corollaries

theorem equivariantPrincipalisationAllFieldsLargeCharacteristic_dense_support_finiteType (d : ℕ) :
    ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → p₀ ≤ p →
      ∀ (k : Type u) [Field k] [CharP k p] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)),
        ResolutionHypotheses d f → ∀ I : X.IdealSheafData, IsNonzeroAtGenericPoints I →
          ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
            PrincipalisationConclusion I J π U ∧ EquivarianceConclusion f I J π ∧
            Dense ((π ⁻¹ᵁ U : W.Opens) : Set W) ∧
            singularLocus X ⊆ (J.support : Set X) ∧
            ∀ V : X.affineOpens, (J.ideal V).FG := by
  obtain ⟨p₀, hp₀⟩ := LargeCharacteristic.equivariantPrincipalisationAllFieldsLargeCharacteristic.{u} d
  refine ⟨p₀, fun p hp hle k _ _ X f hX I hI => ?_⟩
  obtain ⟨J, W, π, U, hC, hE⟩ := hp₀ p hp hle hp k X f hX I hI
  have := corollaries_isLocallyNoetherian_of_resolutionHypotheses hX
  obtain ⟨-, h1, h2, h3⟩ := corollaries_principalisationConclusion_extend hC
  exact ⟨J, W, π, U, hC, hE, h1, h2, h3⟩

end LargeCharacteristic.Corollaries
