import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TorsorConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TrivialTorsors
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.TorusActionConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.ChartConditions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits LaurentPolynomial

universe u

section

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.chartAction {X' W' : Scheme.{u}} (pr' : W' ⟶ X') (τ' : Γ(W', ⊤)ˣ) (c' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X') (U' : X'.affineOpens) :
    ↑(pr' ⁻¹ᵁ U'.1) ⟶ X' :=
  (pr' ⁻¹ᵁ U'.1).toSpecΓ ≫
    Spec.map (CommRingCat.ofHom ((eval₂ (pr'.app U'.1).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.restrictUnit τ' (pr' ⁻¹ᵁ U'.1))).comp (c'.coaction U'))) ≫
    U'.2.fromSpec

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.ActionOfChartAgreement : Prop :=
  ∀ {X' W' : Scheme.{u}} (c' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X') (pr' act' : W' ⟶ X') (τ' : Γ(W', ⊤)ˣ), c'.IsAdmissible → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.IsTrivialTorusTorsor pr' τ' →
    (∀ U' ∈ c'.charts, (pr' ⁻¹ᵁ U'.1).ι ≫ act' = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.chartAction pr' τ' c' U') → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.IsTorusActionOf c' pr' act' τ'

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.PulledActionChartAgreement : Prop :=
  ∀ {X X' W W' : Scheme.{u}} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (c' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X') (ν : X' ⟶ X) (K : X.IdealSheafData)
    (pr act : W ⟶ X) (τ : Γ(W, ⊤)ˣ) (pr' act' : W' ⟶ X') (νW : W' ⟶ W),
    c.IsAdmissible → c'.IsAdmissible → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.IsEquivariant c c' ν → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν K → K.comap act = K.comap pr → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.IsTorusActionOf c pr act τ →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.IsTrivialTorusTorsor pr' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.unitPullback νW τ) → IsReduced W' → IsPullback pr' νW ν pr → IsPullback act' νW ν act →
    ∀ U' ∈ c'.charts, (pr' ⁻¹ᵁ U'.1).ι ≫ act' = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.chartAction pr' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.unitPullback νW τ) c' U'

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.ChartActionOver : Prop :=
  ∀ {X X' W W' : Scheme.{u}} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (c' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X') (ν : X' ⟶ X) (pr act : W ⟶ X) (τ : Γ(W, ⊤)ˣ)
    (pr' : W' ⟶ X') (νW : W' ⟶ W),
    c.IsAdmissible → c'.IsAdmissible → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.IsEquivariant c c' ν → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.IsTorusActionOf c pr act τ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.IsTrivialTorusTorsor pr' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.unitPullback νW τ) → IsPullback pr' νW ν pr →
    ∀ U' ∈ c'.charts, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.chartAction pr' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.unitPullback νW τ) c' U' ≫ ν = (pr' ⁻¹ᵁ U'.1).ι ≫ νW ≫ act

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.NormalizedBlowupLiftUnique : Prop :=
  ∀ {X X' Z : Scheme.{u}} (ν : X' ⟶ X) (K : X.IdealSheafData) (g1 g2 : Z ⟶ X'), IsReduced Z → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν K →
    g1 ≫ ν = g2 ≫ ν → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (K.comap (g1 ≫ ν)) →
    (∀ O : X'.Opens, Dense (O : Set X') → Dense ((g2 ⁻¹ᵁ O : Z.Opens) : Set Z)) → g1 = g2

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.ActionComapEffectiveCartier : Prop :=
  ∀ {X X' W W' : Scheme.{u}} (ν : X' ⟶ X) (K : X.IdealSheafData) (pr act : W ⟶ X) (τ : Γ(W, ⊤)ˣ) (pr' : W' ⟶ X')
    (νW : W' ⟶ W), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν K → K.comap act = K.comap pr → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.IsTrivialTorusTorsor pr' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.unitPullback νW τ) → IsPullback pr' νW ν pr →
    ∀ O : W'.Opens, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (K.comap (O.ι ≫ νW ≫ act))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.ChartActionOpenMap : Prop :=
  ∀ {X' W' : Scheme.{u}} (c' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X') (pr' : W' ⟶ X') (τ' : Γ(W', ⊤)ˣ), c'.IsAdmissible → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.IsTrivialTorusTorsor pr' τ' →
    ∀ U' ∈ c'.charts, IsOpenMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.chartAction pr' τ' c' U').base

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.ChartConditions
