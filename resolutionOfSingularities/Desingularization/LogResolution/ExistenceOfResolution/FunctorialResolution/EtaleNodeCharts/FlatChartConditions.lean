import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.NodeChartCover.NodeChartCovers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.FlatOverBase
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RegularizingBlowups
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.EtaleLocalInvariants
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.HorizontalAndVerticalParts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.SingularLocusAndCenters
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.StageConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowupsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.FlatChartConditions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

section

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.IsPullbackRule (p : ℕ) [Fact p.Prime] (K : Type u) (Adm : K → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p → Prop)
    (J : K → ∀ E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p, E.EE.IdealSheafData) : Prop :=
  ∀ (κ : K) (E E' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (f : E'.EE ⟶ E.EE), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E' → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsSetupHom f → Surjective f →
    (∃ n ≤ 1, SmoothOfRelativeDimension n f) → _root_.Desingularization.LogResolution.ExistenceOfResolution.IsQuasiProjectiveOver E'.s → Adm κ E → J κ E' = (J κ E).comap f

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.PullbackRulesAgreeOnPairs (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (K : Type u) (Adm : K → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p → Prop) (J : K → ∀ E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p, E.EE.IdealSheafData),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.IsPullbackRule p K Adm J →
    ∀ (κ : K) (E E' U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (f : E'.EE ⟶ E.EE) (al be : U.EE ⟶ E'.EE), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsSetupHom f → Surjective f →
      (∃ n ≤ 1, SmoothOfRelativeDimension n f) → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsSetupHom al → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsSetupHom be → Etale al → Etale be →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E' → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase U → _root_.Desingularization.LogResolution.ExistenceOfResolution.IsQuasiProjectiveOver E'.s → _root_.Desingularization.LogResolution.ExistenceOfResolution.IsQuasiProjectiveOver U.s → Adm κ E →
      (J κ E).comap (al ≫ f) = (J κ E).comap (be ≫ f)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.IsFlatRule (p : ℕ) [Fact p.Prime] (K : Type u) (Adm : K → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p → Prop)
    (J : K → ∀ E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p, E.EE.IdealSheafData) : Prop :=
  (∀ (κ : K) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E → Adm κ E → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRegularizingCenterIdeal E (J κ E)) ∧
  ∀ (κ : K) (E E' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (f : E'.EE ⟶ E.EE), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E' → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsSetupHom f → Surjective f →
    (∃ n ≤ 1, SmoothOfRelativeDimension n f) → _root_.Desingularization.LogResolution.ExistenceOfResolution.IsQuasiProjectiveOver E'.s → Adm κ E →
    J κ E' = (J κ E).comap f ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRegularizingCenterIdeal E' (J κ E')

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.FlatRulesPairInvariant (p : ℕ) [Fact p.Prime] : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleNeighborhood.{u} p →
  ∀ (XX : Scheme.{u}) (π : XX.IdealSheafData) (ch : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.NodeChartCover.{u} p XX π) (K : Type u) (Adm : K → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p → Prop)
    (J : K → ∀ E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p, E.EE.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.IsFlatRule p K Adm J →
    ∀ κ : Fin ch.n → K, (∀ k, Adm (κ k) (ch.E k)) → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.IsPairwiseInvariant ch (fun k => J (κ k) (ch.E k))

end

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.ExistsFlatPartResolution (p : ℕ) [Fact p.Prime] : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.SingularLocusIdealComap.{u} → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistsBoundedFunctorialRegularizingBlowup.{u} p → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleNeighborhood.{u} p →
  ∀ (j : ℕ) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) (W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (w : W.X), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.IsShrunkNeighborhood R p W w →
  ∀ (XX : Scheme.{u}) (q : XX ⟶ (R.T W).Y j), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.IsCanonicalNormalizedBlowup R p W q →
  ∃ (Jf : XX.IdealSheafData) (Xf : Scheme.{u}) (πf : Xf ⟶ XX),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup πf Jf ∧ (∀ x : Xf, πf x ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime XX p → IsRegularLocalRing (Xf.presheaf.stalk x)) ∧
    (Jf.support : Set XX) ⊆ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).comap q).support \ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime XX p ∧
    IsNowhereDense (Jf.support : Set XX) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.IsEtaleLocalInvariant R W w q Jf

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.ExistsCanonicalCenter (p : ℕ) [Fact p.Prime] : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.SingularLocusIdealComap.{u} → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistsBoundedFunctorialRegularizingBlowup.{u} p → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HasFunctorialResolutionCharP.{u} → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleNeighborhood.{u} p →
  ∀ (j : ℕ) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) (W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (w : W.X), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.IsShrunkNeighborhood R p W w →
  ∀ (XX : Scheme.{u}) (q : XX ⟶ (R.T W).Y j), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.IsCanonicalNormalizedBlowup R p W q →
  ∃ (Jx : XX.IdealSheafData) (Xp : Scheme.{u}) (π₂ : Xp ⟶ XX),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π₂ Jx ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.IsRegularScheme Xp ∧ (Jx.support : Set XX) ⊆ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).comap q).support ∧
    IsNowhereDense (Jx.support : Set XX) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).comap q).comap π₂) ∧
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.IsEtaleLocalInvariant R W w q Jx

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.LocallyCanonicalMixedChar : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistsBoundedFunctorialRegularizingBlowup.{u} p → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HasFunctorialResolutionCharP.{u} → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalInvariantOfEtaleInvariant.{u} → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExistsLocallyCanonicalOfNormalizedBlowup.{u} → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleNeighborhood.{u} p →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComp.{u} → ∀ (j : ℕ) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyCanonicalCharP p R

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.FlatChartConditions
