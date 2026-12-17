import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.PullbackConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.FlatOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.PullbackConditions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.towerProjectionFirst {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er) (j : Fin κ.L) :
    (U.T2.level κ.L').2.V ⟶ (U.T1.level j).2.V :=
  U.T2.toBase κ.L' ≫ U.ι ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMap U.T1 κ.L j j.2.le

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.towerProjectionSecond {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er) (j : Fin κ.L') :
    (U.T2.level κ.L').2.V ⟶ (U.T2.level j).2.V :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMap U.T2 κ.L' j j.2.le

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.IsLiftedPullbackMap {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {E E' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} (f : E'.EE ⟶ E.EE) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E) (D' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E')
    (f' : D'.Er.EE ⟶ D.Er.EE) : Prop :=
  IsPullback f' D'.q D.q f ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootedSetupHom (E := D.Er) (E' := D'.Er) f' ∧ f'.appTop D.Er.T' = D'.Er.T' ∧
    ∃ v : Γ(E'.EE, ⊤), IsUnit v ∧ f'.appTop D.Er.w = D'.q.appTop v * D'.Er.w

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.FiberIdealsCommuteWithPullback (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr → ∀ (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents) (E E' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (f : E'.EE ⟶ E.EE)
    (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E) (D' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E'), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E' → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsSetupHom f → Surjective f → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsDescentDatum Tr κ δ E D →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsDescentDatum Tr κ δ E' D' → ∀ (f' : D'.Er.EE ⟶ D.Er.EE), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.IsLiftedPullbackMap f D D' f' → ∀ h : D'.Nu ⟶ D.Nu,
      h ≫ D.ν ≫ D.Er.I.subschemeι = D'.ν ≫ D'.Er.I.subschemeι ≫ f' →
      IsPullback h (D'.ν ≫ D'.Er.I.subschemeι ≫ D'.q) (D.ν ≫ D.Er.I.subschemeι ≫ D.q) f →
    ∃ hY : D'.U.Ifff.subscheme ⟶ D.U.Ifff.subscheme,
      IsPullback hY D'.φ D.φ h ∧ D'.centerIdealProduct δ = (D.centerIdealProduct δ).comap hY ∧ D'.weightIdealProduct = D.weightIdealProduct.comap hY

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.RunCommutesWithPullback (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr → ∀ (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents) (E E' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (f : E'.EE ⟶ E.EE)
    (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E) (D' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E'), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E' → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsSetupHom f → Surjective f → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsDescentDatum Tr κ δ E D →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsDescentDatum Tr κ δ E' D' → ∀ (f' : D'.Er.EE ⟶ D.Er.EE), IsPullback f' D'.q D.q f → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootedSetupHom (E := D.Er) (E' := D'.Er) f' →
    ∃ g2 : (D'.U.T2.level κ.L').2.V ⟶ (D.U.T2.level κ.L').2.V,
      IsPullback g2 D'.U.secondTowerToBase D.U.secondTowerToBase f' ∧ D'.U.Ifff = D.U.Ifff.comap g2 ∧
      (∀ j : Fin κ.L, (D'.U.K1 j).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.towerProjectionFirst D'.U j) = ((D.U.K1 j).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.towerProjectionFirst D.U j)).comap g2) ∧
      (∀ j : Fin κ.L', (D'.U.K2 j).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.towerProjectionSecond D'.U j) = ((D.U.K2 j).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.towerProjectionSecond D.U j)).comap g2)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.DescentMapUnique (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr → ∀ (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents) (E E' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E)
    (D' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E'), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E' → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsDescentDatum Tr κ δ E D → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsDescentDatum Tr κ δ E' D' →
    ∀ a b : D'.U.Ifff.subscheme ⟶ D.Nu,
      a ≫ D.ν ≫ D.Er.I.subschemeι = b ≫ D.ν ≫ D.Er.I.subschemeι → a = b

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.WeightIdealsCommuteWithPullback (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr → ∀ (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents) (E E' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (f : E'.EE ⟶ E.EE)
    (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E) (D' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E'), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E' → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsSetupHom f → Surjective f → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsDescentDatum Tr κ δ E D →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsDescentDatum Tr κ δ E' D' → ∀ (f' : D'.Er.EE ⟶ D.Er.EE), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.IsLiftedPullbackMap f D D' f' → ∀ h : D'.Nu ⟶ D.Nu,
      h ≫ D.ν ≫ D.Er.I.subschemeι = D'.ν ≫ D'.Er.I.subschemeι ≫ f' →
    ∀ hY : D'.U.Ifff.subscheme ⟶ D.U.Ifff.subscheme, IsPullback hY D'.φ D.φ h →
      hY ≫ D.U.Ifff.subschemeι ≫ D.U.secondTowerToBase = D'.U.Ifff.subschemeι ≫ D'.U.secondTowerToBase ≫ f' →
      ∀ l : ℕ, l < κ.r0 → D'.Il l = (D.Il l).comap hY

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.SaturationCommutesWithFlatPullback : Prop :=
  ∀ (X Y : Scheme.{u}) (g : Y ⟶ X), Flat g → ∀ (A J : X.IdealSheafData) (t : Γ(X, ⊤)),
    (∀ (W : X.affineOpens) (a : Γ(X, W.1)),
      a ∈ J.ideal W ↔ ∃ k : ℕ, (X.presheaf.map (homOfLE le_top).op t) ^ k * a ∈ A.ideal W) →
    ∀ (W : Y.affineOpens) (b : Γ(Y, W.1)),
      b ∈ (J.comap g).ideal W ↔ ∃ k : ℕ, (Y.presheaf.map (homOfLE le_top).op (g.appTop t)) ^ k * b ∈ (A.comap g).ideal W

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.PullbackConditions
