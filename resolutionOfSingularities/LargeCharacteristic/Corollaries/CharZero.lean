import LargeCharacteristic.Corollaries.Basic
import LargeCharacteristic.CharZero.ResolutionCharZero

universe u

open CategoryTheory AlgebraicGeometry Topology

namespace LargeCharacteristic.Corollaries

theorem equivariantPrincipalisationAllFieldsCharZero_dense_support_finiteType (d : ℕ) :
    ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)),
      ResolutionHypotheses d f → ∀ I : X.IdealSheafData, IsNonzeroAtGenericPoints I →
        ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
          PrincipalisationConclusion I J π U ∧ EquivarianceConclusion f I J π ∧
          Dense ((π ⁻¹ᵁ U : W.Opens) : Set W) ∧
          singularLocus X ⊆ (J.support : Set X) ∧
          ∀ V : X.affineOpens, (J.ideal V).FG := by
  intro k _ _ X f hX I hI
  obtain ⟨J, W, π, U, hC, hE⟩ :=
    CharZero.equivariantPrincipalisationAllFieldsCharZero.{u} d k X f hX I hI
  have := corollaries_isLocallyNoetherian_of_resolutionHypotheses hX
  obtain ⟨-, h1, h2, h3⟩ := corollaries_principalisationConclusion_extend hC
  exact ⟨J, W, π, U, hC, hE, h1, h2, h3⟩

theorem principalisationAllFieldsCharZero_dense_support_finiteType (d : ℕ) :
    ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)),
      ResolutionHypotheses d f → ∀ I : X.IdealSheafData, IsNonzeroAtGenericPoints I →
        ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
          PrincipalisationConclusion I J π U ∧
          Dense ((π ⁻¹ᵁ U : W.Opens) : Set W) ∧
          singularLocus X ⊆ (J.support : Set X) ∧
          ∀ V : X.affineOpens, (J.ideal V).FG := by
  intro k _ _ X f hX I hI
  obtain ⟨J, W, π, U, hC⟩ := CharZero.principalisationAllFieldsCharZero.{u} d k X f hX I hI
  have := corollaries_isLocallyNoetherian_of_resolutionHypotheses hX
  exact ⟨J, W, π, U, corollaries_principalisationConclusion_extend hC⟩

theorem resolutionAllFieldsCharZero_dense_support_finiteType (d : ℕ) :
    ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)),
      ResolutionHypotheses d f →
        ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
          ResolutionConclusion J π U ∧
          Dense ((π ⁻¹ᵁ U : W.Opens) : Set W) ∧
          (J.support : Set X) = singularLocus X ∧
          (J.support : Set X) = (U : Set X)ᶜ ∧
          ∀ V : X.affineOpens, (J.ideal V).FG := by
  intro k _ _ X f hX
  obtain ⟨J, W, π, U, hC⟩ := CharZero.resolutionAllFieldsCharZero.{u} d k X f hX
  have := corollaries_isLocallyNoetherian_of_resolutionHypotheses hX
  exact ⟨J, W, π, U, corollaries_resolutionConclusion_extend hC⟩

theorem principalisationExcellentRational_dense_support_finiteType (d : ℕ) :
    ∀ X : Scheme.{u}, ExcellentHypotheses d X → RationalsInGlobalSections X →
      ∀ I : X.IdealSheafData, IsNonzeroAtGenericPoints I →
        ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
          PrincipalisationConclusion I J π U ∧
          Dense ((π ⁻¹ᵁ U : W.Opens) : Set W) ∧
          singularLocus X ⊆ (J.support : Set X) ∧
          ∀ V : X.affineOpens, (J.ideal V).FG := by
  intro X hX hQ I hI
  obtain ⟨J, W, π, U, hC⟩ := CharZero.principalisationExcellentRational.{u} d X hX hQ I hI
  have := corollaries_isLocallyNoetherian_of_isExcellentScheme hX.2.2.1
  exact ⟨J, W, π, U, corollaries_principalisationConclusion_extend hC⟩

theorem resolutionExcellentRational_dense_support_finiteType (d : ℕ) :
    ∀ X : Scheme.{u}, ExcellentHypotheses d X → RationalsInGlobalSections X →
        ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
          ResolutionConclusion J π U ∧
          Dense ((π ⁻¹ᵁ U : W.Opens) : Set W) ∧
          (J.support : Set X) = singularLocus X ∧
          (J.support : Set X) = (U : Set X)ᶜ ∧
          ∀ V : X.affineOpens, (J.ideal V).FG := by
  intro X hX hQ
  obtain ⟨J, W, π, U, hC⟩ := CharZero.resolutionExcellentRational.{u} d X hX hQ
  have := corollaries_isLocallyNoetherian_of_isExcellentScheme hX.2.2.1
  exact ⟨J, W, π, U, corollaries_resolutionConclusion_extend hC⟩

end LargeCharacteristic.Corollaries
