import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.CoactionConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.HomogeneousIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.CoactionConditions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.multiplicativeGroupOver {X : Scheme.{u}} (U : X.affineOpens) : Scheme.{u} :=
  Spec (CommRingCat.of (LaurentPolynomial Γ(X, U.1)))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.actionMorphism {X : Scheme.{u}} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (U : X.affineOpens) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.multiplicativeGroupOver U ⟶ X :=
  Spec.map (CommRingCat.ofHom (c.coaction U)) ≫ U.2.fromSpec

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.projectionMorphism {X : Scheme.{u}} (U : X.affineOpens) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.multiplicativeGroupOver U ⟶ X :=
  Spec.map (CommRingCat.ofHom (LaurentPolynomial.C : Γ(X, U.1) →+* LaurentPolynomial Γ(X, U.1))) ≫ U.2.fromSpec

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.NormsAgreeAtChartPoints (p : ℕ) [Fact p.Prime] {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (U : X.V.affineOpens) (J J' : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.multiplicativeGroupOver U).IdealSheafData) :
    Prop :=
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
    ∀ (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.multiplicativeGroupOver U) p) (j : χ.S →+* WittVector p O),
      χ.IsStrict (X.π.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.projectionMorphism U)) (fun m => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.projectionMorphism U).base ⁻¹' X.B m) → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j J = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j J'

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.BoundaryIdealHomogeneous (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p)
    (q : Er.EE ⟶ E.EE) (t : Er.EE ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))) (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LiftedRunConditions Tr κ E Er q t U → ∀ cV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction U.firstOpen.V, cV.IsAdmissible → cV.IsWeightedOver Er q U.firstOpenToBase → cV.IsHomogeneousIdeal U.firstOpen.π

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.CentreIdealNormsAgreeUnderAction (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p)
    (q : Er.EE ⟶ E.EE) (t : Er.EE ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))) (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LiftedRunConditions Tr κ E Er q t U → ∀ cV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction U.firstOpen.V, cV.IsAdmissible → cV.IsWeightedOver Er q U.firstOpenToBase → ∀ W ∈ cV.charts,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.NormsAgreeAtChartPoints p U.firstOpen W (U.Ka.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.actionMorphism cV W)) (U.Ka.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.projectionMorphism W)) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.NormsAgreeAtChartPoints p U.firstOpen W (U.Kb.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.actionMorphism cV W)) (U.Kb.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.projectionMorphism W))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.ActionPullbackEqOfNormsAgree (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X.V), c.IsAdmissible → ∀ U ∈ c.charts,
    X.π.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.actionMorphism c U) = X.π.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.projectionMorphism U) →
    ∀ K : X.V.IdealSheafData, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegrallyClosedIdealSheaf K → (K.support : Set X.V) ⊆ X.π.support →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.NormsAgreeAtChartPoints p X U (K.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.actionMorphism c U)) (K.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.projectionMorphism U)) → K.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.actionMorphism c U) = K.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.projectionMorphism U)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.ProjectionAndActionSmooth : Prop :=
  ∀ {X : Scheme.{u}} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X), c.IsAdmissible → ∀ U ∈ c.charts, Smooth (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.projectionMorphism U) ∧ Smooth (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.actionMorphism c U)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.ProductWithMultiplicativeGroupPreservesSetup (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (U : X.V.affineOpens),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsColoredSncScheme p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.projectionMorphism U ≫ X.str) (X.π.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.projectionMorphism U)) (fun m => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.projectionMorphism U).base ⁻¹' X.B m)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.CoactionConditions
