import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.ActionsFromLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.TorusActionConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TorsorConditions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.unitPullback {W W' : Scheme.{u}} (g : W' ⟶ W) (τ : Γ(W, ⊤)ˣ) : Γ(W', ⊤)ˣ :=
  Units.map ((g.appTop).hom : Γ(W, ⊤) →* Γ(W', ⊤)) τ

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.IsTrivialTorusTorsor {X W : Scheme.{u}} (pr : W ⟶ X) (τ : Γ(W, ⊤)ˣ) : Prop :=
  ∀ U : X.affineOpens, IsAffineOpen (pr ⁻¹ᵁ U.1) ∧
    Function.Bijective (LaurentPolynomial.eval₂ (pr.app U.1).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.restrictUnit τ (pr ⁻¹ᵁ U.1)))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TrivialTorusTorsorOfAction : Prop :=
  ∀ {X W : Scheme.{u}} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (pr act : W ⟶ X) (τ : Γ(W, ⊤)ˣ), c.IsAdmissible → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.IsTorusActionOf c pr act τ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.IsTrivialTorusTorsor pr τ

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TrivialTorusTorsorPullback : Prop :=
  ∀ {X X' W W' : Scheme.{u}} (pr : W ⟶ X) (τ : Γ(W, ⊤)ˣ) (ν : X' ⟶ X) (pr' : W' ⟶ X') (νW : W' ⟶ W),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.IsTrivialTorusTorsor pr τ → IsPullback pr' νW ν pr → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.IsTrivialTorusTorsor pr' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.unitPullback νW τ)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.PullbackIsAction : Prop :=
  ∀ {X X' W W' : Scheme.{u}} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (c' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X') (ν : X' ⟶ X) (K : X.IdealSheafData)
    (pr act : W ⟶ X) (τ : Γ(W, ⊤)ˣ) (pr' act' : W' ⟶ X') (νW : W' ⟶ W),
    c.IsAdmissible → c'.IsAdmissible → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.IsEquivariant c c' ν → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν K → K.comap act = K.comap pr → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.IsTorusActionOf c pr act τ →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.IsTrivialTorusTorsor pr' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.unitPullback νW τ) → IsReduced W' → IsPullback pr' νW ν pr → IsPullback act' νW ν act →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.IsTorusActionOf c' pr' act' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.unitPullback νW τ)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.ActionLiftExists : Prop :=
  ∀ {X X' W W' : Scheme.{u}} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (c' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X') (ν : X' ⟶ X) (K : X.IdealSheafData)
    (pr act : W ⟶ X) (τ : Γ(W, ⊤)ˣ) (pr' act' : W' ⟶ X') (νW : W' ⟶ W),
    c.IsAdmissible → c'.IsAdmissible → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.IsEquivariant c c' ν → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν K → K.comap act = K.comap pr → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.IsTorusActionOf c pr act τ →
    IsReduced W' → IsPullback pr' νW ν pr → IsPullback act' νW ν act →
    ∃ τ' : Γ(W', ⊤)ˣ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.IsTorusActionOf c' pr' act' τ'

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TorsorConditions
