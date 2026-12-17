import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRules
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.OrderRules
open AlgebraicGeometry CategoryTheory

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IdealSheafOfStalksProperties : Prop :=
  ∀ (V : Scheme.{u}) (J : ∀ x : V, Ideal (V.presheaf.stalk x)), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsLocallyGenerated V J →
    (∀ x : V, x ∈ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.idealSheafOfStalks V J).support : Set V) ↔ J x ≠ ⊤) ∧
    (∀ (U : V.affineOpens) (s : Finset Γ(V, U.1)),
      (∀ (y : V) (hy : y ∈ U.1), J y = Ideal.span ((V.presheaf.germ U.1 y hy).hom '' ↑s)) →
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.idealSheafOfStalks V J).ideal U = Ideal.span ↑s) ∧
    ∀ (V' : Scheme.{u}) (g : V' ⟶ V),
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.idealSheafOfStalks V J).comap g = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.idealSheafOfStalks V' (fun y => (J (g.base y)).map (g.stalkMap y).hom)

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.OrderRule where
  order : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidClass.{u} → ∀ (M : Type u) [CommMonoid M], (M →* Multiplicative ℕ) → ℕ

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.OrderRule.toMonoidalRule (O : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.OrderRule.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRule.{u} :=
  ⟨fun T M _ => {m | ∀ u : M →* Multiplicative ℕ, O.order T M u ≤ Multiplicative.toAdd (u m)}⟩

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.OrderRule.IsAdmissible (O : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.OrderRule.{u}) : Prop :=
  (∀ (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidClass.{u}) (M M' : Type u) [CommMonoid M] [CommMonoid M'], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M' → T M → T M' →
      ∀ (e : M ≃* M') (u : M' →* Multiplicative ℕ), O.order T M' u = O.order T M (u.comp e.toMonoidHom)) ∧
  (∀ (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidClass.{u}) (M : Type u) [CommMonoid M], O.order T M 1 = 0) ∧
  (∀ (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidClass.{u}) (M M' : Type u) [CommMonoid M] [CommMonoid M'], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.HasFinitelyManyTypes T → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M' → T M → T M' →
      ∀ q : M →* M', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsFaceQuotient q → ∀ u : M' →* Multiplicative ℕ, O.order T M' u = O.order T M (u.comp q)) ∧
  (∀ (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidClass.{u}) (M : Type u) [CommMonoid M], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.HasFinitelyManyTypes T → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M → T M →
      ∃ L : Finset (M × M), L.Nonempty ∧ ∀ u : M →* Multiplicative ℕ,
        (∀ p ∈ L, (O.order T M u : ℤ) ≤ ((Multiplicative.toAdd (u p.1) : ℕ) : ℤ) - ((Multiplicative.toAdd (u p.2) : ℕ) : ℤ)) ∧
        ∃ p ∈ L, (O.order T M u : ℤ) = ((Multiplicative.toAdd (u p.1) : ℕ) : ℤ) - ((Multiplicative.toAdd (u p.2) : ℕ) : ℤ)) ∧
  (∀ (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidClass.{u}) (M : Type u) [CommMonoid M], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.HasFinitelyManyTypes T → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M → T M →
      ∃ s : Finset M, (↑s ⊆ O.toMonoidalRule.centerSet T M) ∧ ∀ k ∈ O.toMonoidalRule.centerSet T M, ∃ i ∈ s, ∃ p : M, k = i * p) ∧
  (∀ (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidClass.{u}) (M : Type u) [CommMonoid M], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.HasFinitelyManyTypes T → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M → T M →
      ∀ k ∈ O.toMonoidalRule.centerSet T M, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsSaturated (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartMonoid (O.toMonoidalRule.centerSet T M) k) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.HasFreeSharpening (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartMonoid (O.toMonoidalRule.centerSet T M) k))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRuleOfOrderRuleAdmissible : Prop := ∀ O : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.OrderRule.{u}, O.IsAdmissible → O.toMonoidalRule.IsAdmissible

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.AdmissibleOrderRuleExists : Prop := ∃ O : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.OrderRule.{u}, O.IsAdmissible

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.OrderRules
