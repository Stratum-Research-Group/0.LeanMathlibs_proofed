import Desingularization.FunctorialResolution.Ingredients.FlatBaseChangeProperties
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.FunctorialResolution.Ingredients

def LocalizationStalkIso : Prop :=
  ∀ (X Z : Scheme.{u}) (f : Z ⟶ X) (x : X) (z : (pullback f (X.fromSpecStalk x) : Scheme.{u})),
    IsIso ((pullback.fst f (X.fromSpecStalk x)).stalkMap z)

def RegularAscendsAlongSmooth : Prop :=
  ∀ (X Y B : Scheme.{u}) (f : Y ⟶ X) [Smooth f] (y : Y) (h : B ⟶ Spec (X.presheaf.stalk (f y))),
    (∀ b : B, IsRegularLocalRing (B.presheaf.stalk b)) →
    ∀ b' : (pullback h (Spec.map (f.stalkMap y)) : Scheme.{u}), IsRegularLocalRing ((pullback h (Spec.map (f.stalkMap y))).presheaf.stalk b')

def RegularDescendsAlongSmooth : Prop :=
  ∀ (X Y B : Scheme.{u}) (f : Y ⟶ X) [Smooth f] (y : Y) (h : B ⟶ Spec (X.presheaf.stalk (f y))),
    Surjective (pullback.fst h (Spec.map (f.stalkMap y))) →
    (∀ b' : (pullback h (Spec.map (f.stalkMap y)) : Scheme.{u}),
      IsRegularLocalRing ((pullback h (Spec.map (f.stalkMap y))).presheaf.stalk b')) →
    ∀ b : B, IsRegularLocalRing (B.presheaf.stalk b)

end Desingularization.FunctorialResolution.Ingredients
