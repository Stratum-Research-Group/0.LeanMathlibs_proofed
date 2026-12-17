import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.CoactionConditions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.IsHomogeneousOnStrata {p : ℕ} [Fact p.Prime] {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X.V) : Prop :=
  c.IsHomogeneousIdeal X.π ∧ c.IsHomogeneousIdeal X.Tm ∧
    ∀ m : Fin s, ∃ Im : X.V.IdealSheafData, c.IsHomogeneousIdeal Im ∧ (Im.support : Set X.V) = X.B m

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.CoactionOnInitialVariety (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p)
    (q : Er.EE ⟶ E.EE) (t : Er.EE ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))) (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LiftedRunConditions Tr κ E Er q t U → ∃ c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction U.X0.V, c.IsAdmissible ∧ c.IsWeightedOver Er q U.e0 ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.IsHomogeneousOnStrata U.X0 c ∧
      c.IsHomogeneousIdeal ((Er.idealSupParamPow κ.N).comap U.e0)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.CoactionAlongTower (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr →
  ∀ (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) {Y0 : Scheme.{u}} (q : Er.EE ⟶ Y0) (s0 : ℕ) (X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0) (f : X0.V ⟶ Er.EE)
    (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X0.V), c.IsAdmissible → c.IsWeightedOver Er q f → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.IsHomogeneousOnStrata X0 c →
    (∃ n : ℕ, (∀ x : X0.V, ringKrullDim (X0.V.presheaf.stalk x) ≤ n) ∧ 2 * (n + 1) + 1 ≤ X0.r0) →
  ∀ (I : X0.V.IdealSheafData), c.IsHomogeneousIdeal I →
  ∀ (L : ℕ) (Θ : ℕ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (D : ℕ → ℕ) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0) (J K : ∀ j, (T.level j).2.V.IdealSheafData),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr T I L Θ D J K →
    ∃ cL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction (T.level L).2.V, cL.IsAdmissible ∧ cL.IsWeightedOver Er q (T.toBase L ≫ f) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.IsHomogeneousOnStrata (T.level L).2 cL

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.CoactionTransfersToModel (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p)
    (q : Er.EE ⟶ E.EE) (t : Er.EE ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))) (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LiftedRunConditions Tr κ E Er q t U → ∀ cW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction (U.T1.level κ.L).2.V, cW.IsAdmissible → cW.IsWeightedOver Er q U.firstTowerToBase →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.IsHomogeneousOnStrata (U.T1.level κ.L).2 cW →
      ∃ cV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction U.firstOpen.V, cV.IsAdmissible ∧ cV.IsWeightedOver Er q U.firstOpenToBase ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.IsHomogeneousOnStrata U.firstOpen cV ∧ cV.IsHomogeneousIdeal U.I2

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.CoactionRestrictsToOpen : Prop :=
  ∀ {X Y : Scheme.{u}} (ι : Y ⟶ X), IsOpenImmersion ι → ∀ c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X, c.IsAdmissible →
    (∀ y : Y, ∃ U ∈ c.charts, ι.base y ∈ U.1 ∧ (U.1 : Set X) ⊆ Set.range ι.base) →
    ∃ cY : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction Y, cY.IsAdmissible ∧
      (∀ (p : ℕ) [Fact p.Prime] (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) {Y0 : Scheme.{u}} (q : Er.EE ⟶ Y0) (g : X ⟶ Er.EE),
        c.IsWeightedOver Er q g → cY.IsWeightedOver Er q (ι ≫ g)) ∧
      ∀ I : X.IdealSheafData, c.IsHomogeneousIdeal I → cY.IsHomogeneousIdeal (I.comap ι)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.CoactionCoverStable (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p)
    (q : Er.EE ⟶ E.EE) (t : Er.EE ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))) (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LiftedRunConditions Tr κ E Er q t U → ∀ cW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction (U.T1.level κ.L).2.V, cW.IsAdmissible → cW.IsWeightedOver Er q U.firstTowerToBase →
      ∀ x ∈ Set.range U.ι.base, ∃ W ∈ cW.charts, x ∈ W.1 ∧ (W.1 : Set (U.T1.level κ.L).2.V) ⊆ Set.range U.ι.base

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.RunIdealsHomogeneous (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p)
    (q : Er.EE ⟶ E.EE) (t : Er.EE ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))) (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LiftedRunConditions Tr κ E Er q t U → ∀ cV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction U.firstOpen.V, cV.IsAdmissible → cV.IsWeightedOver Er q U.firstOpenToBase → cV.IsHomogeneousIdeal U.Ka ∧ cV.IsHomogeneousIdeal U.Kb

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.TorusCoactionExists (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (q : Er.EE ⟶ E.EE) (t : Er.EE ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOfSameCodim E Er q t → ∃ c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction Er.EE, c.IsAdmissible ∧ c.IsWeightedOver Er q (𝟙 Er.EE) ∧
      ∀ O ∈ c.charts, ∃ U0 : E.EE.affineOpens, IsAffineOpen (q ⁻¹ᵁ U0.1) ∧ O.1 ≤ q ⁻¹ᵁ U0.1

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.CoactionConditions
