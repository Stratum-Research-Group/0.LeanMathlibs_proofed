import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.Defs
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.EtaleOverClosedSubschemeExtends : Prop :=
  ∀ (X F : Scheme.{u}) (I : X.IdealSheafData) (a : F ⟶ I.subscheme), Etale a → ∀ z : F,
    ∃ (V : Scheme.{u}) (f : V ⟶ X) (ι : (I.comap f).subscheme ⟶ F), IsAffine V ∧ Etale f ∧
      IsOpenImmersion ι ∧ z ∈ Set.range ι ∧ (I.comap f).subschemeι ≫ f = ι ≫ a ≫ I.subschemeι

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.ExistsEtaleExtensionOfUnramified (p : ℕ) [Fact p.Prime] (R : ℕ) : Prop :=
  ∀ (V Y : Scheme.{u}) [IsAffine V] (e : Y ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R), IsOpenImmersion e →
    ∀ (g : V ⟶ Y), Etale g → ∀ (J : V.IdealSheafData) (β : J.subscheme ⟶ Y),
    FormallyUnramified β → LocallyOfFiniteType β →
    (β ≫ e).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0) = (J.subschemeι ≫ g ≫ e).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0) →
    (β ≫ e).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 1) = (J.subschemeι ≫ g ≫ e).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 1) →
    ∀ z : J.subscheme, ∃ (W : V.Opens) (γ : W.toScheme ⟶ Y) (k : (J.comap W.ι).subscheme ⟶ J.subscheme),
      J.subschemeι z ∈ W ∧ Etale γ ∧
      (γ ≫ e).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0) = (W.ι ≫ g ≫ e).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0) ∧
      (γ ≫ e).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 1) = (W.ι ≫ g ≫ e).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 1) ∧
      k ≫ J.subschemeι = (J.comap W.ι).subschemeι ≫ W.ι ∧ (J.comap W.ι).subschemeι ≫ γ = k ≫ β

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.Defs
