import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetConstructions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.SpecialFiberInput
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.Defs
open AlgebraicGeometry CategoryTheory

universe u

section

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.restrictParameter {p : ℕ} [Fact p.Prime] {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowup κ E)
    (U : X.D.U.Ifff.subscheme.Opens) : Γ(X.D.U.Ifff.subscheme, U) :=
  X.D.U.Ifff.subscheme.presheaf.map (homOfLE le_top).op (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.boundaryFunction X.D)

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.restrictUnit {p : ℕ} [Fact p.Prime] {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowup κ E)
    (U : X.D.U.Ifff.subscheme.Opens) : Γ(X.D.U.Ifff.subscheme, U) :=
  X.D.U.Ifff.subscheme.presheaf.map (homOfLE le_top).op (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.unitFunction X.D)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.ChartFiniteType (p : ℕ) [Fact p.Prime] : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerStrictTransformRegularProperViaJets.{u} p → ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowup κ E),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.IsSpecialFiberInput Tr κ δ E X → ∀ U : X.D.U.Ifff.subscheme.affineOpens,
      ∃ _ : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Γ(X.D.U.Ifff.subscheme, U.1),
        Algebra.FiniteType (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Γ(X.D.U.Ifff.subscheme, U.1) ∧
        (IsDomain Γ(X.D.U.Ifff.subscheme, U.1) →
          Function.Injective (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Γ(X.D.U.Ifff.subscheme, U.1)))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.ChartParameterWeights (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowup κ E),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.IsSpecialFiberInput Tr κ δ E X → ∀ U ∈ X.D.gY.St,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.restrictParameter X U.1 ∈ X.D.gY.wt U 1 ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.restrictUnit X U.1 ∈ X.D.gY.wt U (-(κ.r0 : ℤ))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.ChartSncOnAffines (p : ℕ) [Fact p.Prime] : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerStrictTransformRegularProperViaJets.{u} p → ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowup κ E),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.IsSpecialFiberInput Tr κ δ E X → ∀ (U : X.D.U.Ifff.subscheme.affineOpens) (P : Ideal Γ(X.D.U.Ifff.subscheme, U.1))
      (_ : P.IsPrime), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.IsRegularSncAt P (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.restrictParameter X U.1 ^ κ.r0 * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.restrictUnit X U.1)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.ChartPrimeNeZero (p : ℕ) [Fact p.Prime] : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerStrictTransformRegularProperViaJets.{u} p → ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowup κ E),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.IsSpecialFiberInput Tr κ δ E X → ∀ U : X.D.U.Ifff.subscheme.affineOpens, IsDomain Γ(X.D.U.Ifff.subscheme, U.1) →
      ((p : ℕ) : Γ(X.D.U.Ifff.subscheme, U.1)) ≠ 0

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.IsSncMonomial (R : Type u) [CommRing R] [IsLocalRing R] (t : R) : Prop :=
  IsRegularLocalRing R ∧
  ∃ (s c : ℕ) (x : Fin s → R) (y : Fin c → R) (a : Fin s → ℕ) (v : Rˣ),
    IsLocalRing.maximalIdeal R = Ideal.span (Set.range x ∪ Set.range y) ∧
    ringKrullDim R = ((s + c : ℕ) : WithBot ℕ∞) ∧ (∀ i, 1 ≤ a i) ∧ t = v * ∏ i, x i ^ a i

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.ChartSncAtPoints (p : ℕ) [Fact p.Prime] : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerStrictTransformRegularProperViaJets.{u} p → ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowup κ E),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.IsSpecialFiberInput Tr κ δ E X → ∀ z : X.D.U.Ifff.subscheme,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.IsSncMonomial (X.D.U.Ifff.subscheme.presheaf.stalk z)
        (X.D.U.Ifff.subscheme.presheaf.germ ⊤ z trivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.boundaryFunction X.D ^ κ.r0 * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.unitFunction X.D))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.ChartNormalCrossingsAtPoints (p : ℕ) [Fact p.Prime] : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerStrictTransformRegularProperViaJets.{u} p → ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowup κ E),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.IsSpecialFiberInput Tr κ δ E X → ∀ z : X.D.U.Ifff.subscheme,
      IsUnit (X.D.U.Ifff.subscheme.presheaf.germ ⊤ z trivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.boundaryFunction X.D ^ κ.r0 * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.unitFunction X.D)) ∨
      ∃ (m : ℕ) (x : Fin m → X.D.U.Ifff.subscheme.presheaf.stalk z) (S : Finset (Fin m)),
        IsLocalRing.maximalIdeal (X.D.U.Ifff.subscheme.presheaf.stalk z) = Ideal.span (Set.range x) ∧
        ringKrullDim (X.D.U.Ifff.subscheme.presheaf.stalk z) = (m : WithBot ℕ∞) ∧ (∀ i ∈ S, Prime (x i)) ∧
        ∀ P : Ideal (X.D.U.Ifff.subscheme.presheaf.stalk z), P.IsPrime →
          X.D.U.Ifff.subscheme.presheaf.germ ⊤ z trivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.boundaryFunction X.D ^ κ.r0 * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.unitFunction X.D) ∈ P → ∃ i ∈ S, x i ∈ P

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.Defs
