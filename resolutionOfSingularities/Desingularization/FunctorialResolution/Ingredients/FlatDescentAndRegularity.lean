import Desingularization.FunctorialResolution.FunctorialBlowupTower.Defs
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.SingleBlowup.BlowupResolutions Desingularization.Functorial IsLocalRing TensorProduct

universe u

namespace Desingularization.FunctorialResolution.Ingredients

def ExistsSmoothSpanOfGenericPoints : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (j : ℕ) (R : Desingularization.FunctorialResolution.FunctorialBlowupTower k j)
    (X₁ X₂ X₃ : Desingularization.Functorial.Variety k) (a : Desingularization.FunctorialResolution.SmoothMorphism X₁ X₂) (b : Desingularization.FunctorialResolution.SmoothMorphism X₃ X₂) (ξ₁ : X₁.scheme) (ξ₃ : X₃.scheme),
    R.IsGenericSingularPoint X₁ ξ₁ → R.IsGenericSingularPoint X₃ ξ₃ → a.f ξ₁ = b.f ξ₃ →
    ∃ (Y : Desingularization.Functorial.Variety k) (c : Desingularization.FunctorialResolution.SmoothMorphism Y X₁) (d : Desingularization.FunctorialResolution.SmoothMorphism Y X₃) (y : Y.scheme),
      R.IsGenericSingularPoint Y y ∧ c.f y = ξ₁ ∧ d.f y = ξ₃ ∧ c.f ≫ a.f = d.f ≫ b.f

def RegularIffOfFlatWithRegularClosedFiber : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A]
    [IsNoetherianRing B] [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Flat A B],
    IsRegularLocalRing (B ⧸ (maximalIdeal A).map (algebraMap A B)) →
    (IsRegularLocalRing A ↔ IsRegularLocalRing B)

def FaithfullyFlatIdealDescent : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B] (b : Ideal B),
    b.map (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B) =
      b.map (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B) →
    (b.comap (algebraMap A B)).map (algebraMap A B) = b

end Desingularization.FunctorialResolution.Ingredients
