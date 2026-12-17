import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.ExistenceConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.FlatOverBase
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetConstructions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction (X : Scheme.{u}) where
  charts : Set X.affineOpens
  coaction : ∀ U : X.affineOpens, Γ(X, U.1) →+* LaurentPolynomial Γ(X, U.1)

section
variable {X : Scheme.{u}}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.IsAdmissible (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) : Prop :=
  (∀ x : X, ∃ U ∈ c.charts, x ∈ U.1) ∧
  (∀ U ∈ c.charts, ∀ V ∈ c.charts, ∀ x : X, x ∈ U.1 → x ∈ V.1 → ∃ W ∈ c.charts, x ∈ W.1 ∧ W.1 ≤ U.1 ∧ W.1 ≤ V.1) ∧
  (∀ U ∈ c.charts, ∀ f : Γ(X, U.1), (c.coaction U f).coeff.sum (fun _ a => a) = f) ∧
  (∀ U ∈ c.charts, ∀ (f : Γ(X, U.1)) (l : ℤ),
    c.coaction U ((c.coaction U f).coeff l) = AddMonoidAlgebra.single l ((c.coaction U f).coeff l)) ∧
  (∀ U ∈ c.charts, ∀ V ∈ c.charts, ∀ h : V.1 ≤ U.1, ∀ (f : Γ(X, U.1)) (l : ℤ),
    (c.coaction V (X.presheaf.map (homOfLE h).op f)).coeff l = X.presheaf.map (homOfLE h).op ((c.coaction U f).coeff l)) ∧
  (∀ U ∈ c.charts, ∀ (l : ℤ) (f : Γ(X, U.1)), c.coaction U f = AddMonoidAlgebra.single l f → X.affineBasicOpen f ∈ c.charts)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.weight (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (U : X.affineOpens) (l : ℤ) : AddSubgroup Γ(X, U.1) where
  carrier := {f | c.coaction U f = AddMonoidAlgebra.single l f}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, ha, hb, AddMonoidAlgebra.single_add]
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    rw [map_neg, ha, AddMonoidAlgebra.single_neg]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.toGrading (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X := ⟨c.charts, c.weight⟩

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.IsEquivariant {Y : Scheme.{u}} (cX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (cY : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction Y) (f : Y ⟶ X) : Prop :=
  (∀ y : Y, ∃ U' ∈ cY.charts, ∃ U ∈ cX.charts, y ∈ U'.1 ∧ U'.1 ≤ f ⁻¹ᵁ U.1) ∧
  ∀ U ∈ cX.charts, ∀ U' ∈ cY.charts, ∀ h : U'.1 ≤ f ⁻¹ᵁ U.1, ∀ (s : Γ(X, U.1)) (l : ℤ),
    (cY.coaction U' (Y.presheaf.map (homOfLE h).op (f.app U.1 s))).coeff l =
      Y.presheaf.map (homOfLE h).op (f.app U.1 ((cX.coaction U s).coeff l))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.IsWeightedOver {p : ℕ} [Fact p.Prime] {X0 Y : Scheme.{u}} (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (q : Er.EE ⟶ X0) (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction Y)
    (f : Y ⟶ Er.EE) : Prop :=
  (∀ y : Y, ∃ U' ∈ c.charts, ∃ U : X0.affineOpens, IsAffineOpen (q ⁻¹ᵁ U.1) ∧ y ∈ U'.1 ∧ U'.1 ≤ f ⁻¹ᵁ (q ⁻¹ᵁ U.1)) ∧
  ∀ (U : X0.affineOpens), ∀ U' ∈ c.charts, ∀ h : U'.1 ≤ f ⁻¹ᵁ (q ⁻¹ᵁ U.1),
    (∀ g : Γ(X0, U.1), Y.presheaf.map (homOfLE h).op (f.app _ (q.app U.1 g)) ∈ c.weight U' 0) ∧
    Y.presheaf.map (homOfLE le_top).op (f.appTop Er.T') ∈ c.weight U' 1 ∧
    Y.presheaf.map (homOfLE le_top).op (f.appTop Er.w) ∈ c.weight U' (-(Er.r0 : ℤ))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.IsHomogeneousIdeal (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (I : X.IdealSheafData) : Prop :=
  ∀ V ∈ c.charts, ∀ g ∈ I.ideal V, ∀ l : ℤ, (c.coaction V g).coeff l ∈ I.ideal V

end

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LiftedRunConditions {p : ℕ} [Fact p.Prime] (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p)
    (q : Er.EE ⟶ E.EE) (t : Er.EE ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))) (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er) : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOfSameCodim E Er q t ∧ κ.IsAdmissible ∧ Er.r0 = κ.r0 ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetupHasJetExponent Er κ.h ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsTwoTowerConstructionViaJets Tr κ Er U

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.NormalizationCarriesCoaction (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (q : Er.EE ⟶ E.EE) (t : Er.EE ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOfSameCodim E Er q t → ∀ (Nu : Scheme.{u}) (ν : Nu ⟶ Er.I.subscheme), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν ⊤ →
      ∃ cN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction Nu, cN.IsAdmissible ∧ cN.IsWeightedOver Er q (ν ≫ Er.I.subschemeι)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LastTowerStageCarriesCoaction (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p)
    (q : Er.EE ⟶ E.EE) (t : Er.EE ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))) (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LiftedRunConditions Tr κ E Er q t U → ∃ cW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction (U.T2.level κ.L').2.V, cW.IsAdmissible ∧ cW.IsWeightedOver Er q U.secondTowerToBase

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.IdealHomogeneousUnderCoaction (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p)
    (q : Er.EE ⟶ E.EE) (t : Er.EE ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))) (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LiftedRunConditions Tr κ E Er q t U → ∀ cW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction (U.T2.level κ.L').2.V, cW.IsAdmissible → cW.IsWeightedOver Er q U.secondTowerToBase → cW.IsHomogeneousIdeal U.Ifff

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.RestrictedCoactionExists (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p)
    (q : Er.EE ⟶ E.EE) (t : Er.EE ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))) (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LiftedRunConditions Tr κ E Er q t U → ∀ cW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction (U.T2.level κ.L').2.V, cW.IsAdmissible → cW.IsWeightedOver Er q U.secondTowerToBase →
      ∃ cY : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction U.Ifff.subscheme, cY.IsAdmissible ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.IsEquivariant cW cY U.Ifff.subschemeι

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.CoactionTransfersAlongLift (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p)
    (q : Er.EE ⟶ E.EE) (t : Er.EE ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))) (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LiftedRunConditions Tr κ E Er q t U → ∀ (Nu : Scheme.{u}) (ν : Nu ⟶ Er.I.subscheme), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν ⊤ →
    ∀ φ : U.Ifff.subscheme ⟶ Nu, φ ≫ ν ≫ Er.I.subschemeι = U.Ifff.subschemeι ≫ U.secondTowerToBase →
    ∀ cN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction Nu, cN.IsAdmissible → cN.IsWeightedOver Er q (ν ≫ Er.I.subschemeι) →
    ∀ cW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction (U.T2.level κ.L').2.V, cW.IsAdmissible → cW.IsWeightedOver Er q U.secondTowerToBase →
    ∀ cY : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction U.Ifff.subscheme, cY.IsAdmissible → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.IsEquivariant cW cY U.Ifff.subschemeι →
      ∃ cY' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction U.Ifff.subscheme, cY'.IsAdmissible ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.IsEquivariant cN cY' φ

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.ComapIdealOnAffine : Prop :=
  ∀ (X Y : Scheme.{u}) (f : Y ⟶ X) (I : X.IdealSheafData) (A : X.affineOpens) (V : Y.affineOpens)
    (h : V.1 ≤ f ⁻¹ᵁ A.1), (I.comap f).ideal V = Ideal.map (f.appLE A.1 V.1 h).hom (I.ideal A)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
