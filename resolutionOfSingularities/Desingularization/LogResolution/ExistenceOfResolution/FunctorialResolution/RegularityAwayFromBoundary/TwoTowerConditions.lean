import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetConstructions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerConditions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerBaseHypotheses {p : ℕ} [Fact p.Prime] (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er) :
    Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr ∧ κ.IsAdmissible ∧ Er.r0 = κ.r0 ∧
  IsIso U.e0 ∧ U.e0 ≫ Er.s = U.X0.str ∧
  U.X0.π = (Scheme.IdealSheafData.ofIdealTop (Ideal.span {Er.boundaryFunction})).comap U.e0 ∧
  U.X0.Tm = (Scheme.IdealSheafData.ofIdealTop (Ideal.span {Er.T'})).comap U.e0 ∧
  U.X0.r0 = κ.r0 ∧ U.X0.n = κ.nmax ∧
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr U.T1 ((Er.idealSupParamPow κ.N).comap U.e0) κ.L κ.Θ1 κ.D1 U.J1 U.K1 ∧
  IsOpenImmersion U.ι ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom (U.T1.level κ.L).2 U.firstOpen U.ι ∧
  (∀ x : (U.T1.level κ.L).2.V, x ∈ Set.range U.ι.base ↔
    ∃ W : (U.T1.level κ.L).2.V.affineOpens, x ∈ W.1 ∧
      ((Er.idealSupParamPow κ.N).comap U.firstTowerToBase).ideal W = ((Er.paramPowIdeal κ.N).comap U.firstTowerToBase).ideal W) ∧
  (∀ W : U.firstOpen.V.affineOpens, U.I2.ideal W = U.Ka.ideal W * U.Kb.ideal W) ∧
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr U.T2 U.I2 κ.L' κ.Θ2 κ.D2 U.J2 U.K2 ∧
  ∀ (W : (U.T2.level κ.L').2.V.affineOpens) (g : Γ((U.T2.level κ.L').2.V, W.1)),
    g ∈ U.Ifff.ideal W ↔ ∃ k : ℕ,
      ((U.T2.level κ.L').2.V.presheaf.map (homOfLE le_top).op (U.secondTowerToBase.appTop Er.T')) ^ k * g ∈ (Er.I.comap U.secondTowerToBase).ideal W

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerHypotheses {p : ℕ} [Fact p.Prime] (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er) :
    Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr ∧ κ.IsAdmissible ∧ Er.r0 = κ.r0 ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetupHasJetExponent Er κ.h ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsTwoTowerConstructionViaJets Tr κ Er U

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.ClosureOfImageInRange (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerBaseHypotheses Tr κ Er U →
    closure (Set.range (U.Ifff.subschemeι ≫ U.T2.toBase κ.L' ≫ U.ι).base) ⊆ Set.range U.ι.base

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.RegularAwayFromBoundary (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerBaseHypotheses Tr κ Er U →
    ∀ z : U.Ifff.subscheme, U.Ifff.subschemeι.base z ∉ ((U.T2.level κ.L').2.π.support : Set (U.T2.level κ.L').2.V) →
      IsRegularLocalRing (U.Ifff.subscheme.presheaf.stalk z)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.HasAdaptedRegularParameters (V : Scheme.{u}) {ι : Type} (B : ι → Set V) (I : V.IdealSheafData) (x : V) : Prop :=
  ∃ (m c : ℕ) (z : Fin m → V.presheaf.stalk x) (σ : {n : ι // x ∈ B n} → Fin m) (τ : Fin c → Fin m),
    Ideal.span (Set.range z) = IsLocalRing.maximalIdeal _ ∧ ringKrullDim (V.presheaf.stalk x) = m ∧
    Function.Injective σ ∧ Function.Injective τ ∧ (∀ n i, σ n ≠ τ i) ∧
    (∀ (n : {n : ι // x ∈ B n}) (x' : V) (h : x' ⤳ x),
      x' ∈ B n.1 ↔ ¬ IsUnit (V.presheaf.stalkSpecializes h (z (σ n)))) ∧
    ∃ (W : V.affineOpens) (e : Fin c → Γ(V, W.1)) (hx : x ∈ W.1),
      I.ideal W = Ideal.span (Set.range e) ∧ ∀ i, V.presheaf.germ W.1 x hx (e i) = z (τ i)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.AdaptedRegularParametersAtBoundary (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerHypotheses Tr κ Er U →
    ∀ x : (U.T2.level κ.L').2.V, x ∈ (U.Ifff.support : Set (U.T2.level κ.L').2.V) →
      x ∈ ((U.T2.level κ.L').2.π.support : Set (U.T2.level κ.L').2.V) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.HasAdaptedRegularParameters (U.T2.level κ.L').2.V (U.T2.level κ.L').2.B U.Ifff x

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerConditions
