import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetConstructions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.PullbackConditions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.RootTorsorDimensionBoundOfSmooth (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (E E' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (f : E'.EE ⟶ E.EE) (n d : ℕ), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsSetupHom f → SmoothOfRelativeDimension n f →
    (∀ x : E.EE, ringKrullDim (E.EE.presheaf.stalk x) ≤ ((d : ℕ) : WithBot ℕ∞)) →
    ∀ (Er' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (q' : Er'.EE ⟶ E'.EE) (t' : Er'.EE ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOf E' Er' q' t' → ∀ x : Er'.EE, ringKrullDim (Er'.EE.presheaf.stalk x) ≤ ((d + n + 1 : ℕ) : WithBot ℕ∞)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.CodimEqOfRootTorsor (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (q : Er.EE ⟶ E.EE) (t : Er.EE ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOf E Er q t → (Er.I.support : Set Er.EE).Nonempty → Er.c = E.c

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.CodimEqOfRootedSetupHom (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (E E' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (f : E'.EE ⟶ E.EE), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootedSetupHom (E := E) (E' := E') f →
    (E'.I.support : Set E'.EE).Nonempty → E'.c = E.c

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.PrincipalIdealSheafComap : Prop :=
  ∀ (X Y : Scheme.{u}) (f : X ⟶ Y) (a : Γ(Y, ⊤)),
    (Scheme.IdealSheafData.ofIdealTop (Ideal.span {a})).comap f =
      Scheme.IdealSheafData.ofIdealTop (Ideal.span {f.appTop a})

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.ComapMulIdealSheaf : Prop :=
  ∀ (X Y : Scheme.{u}) (g : X ⟶ Y) (A B C : Y.IdealSheafData), (∀ W : Y.affineOpens, C.ideal W = A.ideal W * B.ideal W) →
    ∀ W : X.affineOpens, (C.comap g).ideal W = (A.comap g).ideal W * (B.comap g).ideal W

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.FlatLocalEqualityIff (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (X Y : Scheme.{u}) (sX : X ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))), LocallyOfFiniteType sX →
  ∀ (g : Y ⟶ X), Flat g → ∀ (A B : X.IdealSheafData) (y : Y),
    (∃ W' : Y.affineOpens, y ∈ W'.1 ∧ (A.comap g).ideal W' = (B.comap g).ideal W') ↔
      (∃ W : X.affineOpens, g.base y ∈ W.1 ∧ A.ideal W = B.ideal W)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.FlatLocalEqualityDescends (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (X Y : Scheme.{u}) (sX : X ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))), LocallyOfFiniteType sX →
  ∀ (g : Y ⟶ X), Flat g → ∀ (A B : X.IdealSheafData) (y : Y),
    (∃ W' : Y.affineOpens, y ∈ W'.1 ∧ (A.comap g).ideal W' = (B.comap g).ideal W') →
      ∃ W : X.affineOpens, g.base y ∈ W.1 ∧ A.ideal W = B.ideal W

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.WindowDataRestrictsToOpens (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (s : ℕ) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (U : X.V.Opens), ∃ (X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (ι : X'.V ⟶ X.V),
    IsOpenImmersion ι ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom X X' ι ∧ Set.range ι.base = (U : Set X.V)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.SaturationSheafExists : Prop :=
  ∀ (X : Scheme.{u}) (A : X.IdealSheafData) (t : Γ(X, ⊤)), ∃ J : X.IdealSheafData,
    ∀ (W : X.affineOpens) (g : Γ(X, W.1)),
      g ∈ J.ideal W ↔ ∃ k : ℕ, (X.presheaf.map (homOfLE le_top).op t) ^ k * g ∈ A.ideal W

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.IdealPairConditionComap (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Er Er' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (f' : Er'.EE ⟶ Er.EE), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootedSetupHom (E := Er) (E' := Er') f' → Er'.r0 = Er.r0 →
    (Er'.c = Er.c ∨ Er'.I = ⊤) → ∀ (N h : ℕ), 2 ≤ N → h + 3 ≤ N →
    ∀ (s : ℕ) (X X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (g : X'.V ⟶ X.V) (ρ : X.V ⟶ Er.EE) (ρ' : X'.V ⟶ Er'.EE),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom X X' g → ρ' ≫ f' = g ≫ ρ → X.π = Er.boundaryIdeal.comap ρ →
      (∀ x : X.V, ∃ W : X.V.affineOpens, x ∈ W.1 ∧
        ((Er.idealSupParamPow N).comap ρ).ideal W = ((Er.paramPowIdeal N).comap ρ).ideal W) →
      ∀ Ka Kb : X.V.IdealSheafData, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsJetInvariantIdealPair Er N h (Er.c - 1) X ρ Ka Kb →
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsJetInvariantIdealPair Er' N h (Er'.c - 1) X' ρ' (Ka.comap g) (Kb.comap g)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.ExponentConditionComap (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Er Er' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (f' : Er'.EE ⟶ Er.EE), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootedSetupHom (E := Er) (E' := Er') f' → Er'.r0 = Er.r0 →
    (Er'.c = Er.c ∨ Er'.I = ⊤) → ∀ h : ℕ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetupHasJetExponent Er h → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetupHasJetExponent Er' h

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.PullbackConditions
