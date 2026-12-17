import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.NodeChartCover.NodeChartCovers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.HorizontalAndVerticalParts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.SingularLocusAndCenters
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.ChartConditions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.IsNoetherianOfNormalizedBlowup (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (j : ℕ) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) (W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (w : W.X), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.IsShrunkNeighborhood R p W w →
  ∀ (XX : Scheme.{u}) (q : XX ⟶ (R.T W).Y j), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.IsCanonicalNormalizedBlowup R p W q → IsNoetherian XX

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.VerticalLocusClopen (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (j : ℕ) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) (W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (w : W.X), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.IsShrunkNeighborhood R p W w →
  ∀ (XX : Scheme.{u}) (q : XX ⟶ (R.T W).Y j), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.IsCanonicalNormalizedBlowup R p W q →
    IsClopen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime XX p) ∧
    IsClosed ((((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).comap q).support : Set XX) \ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime XX p)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.ExistsPrincipalAffineCover (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (j : ℕ) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) (W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (w : W.X), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.IsShrunkNeighborhood R p W w →
  ∀ (XX : Scheme.{u}) (q : XX ⟶ (R.T W).Y j), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.IsCanonicalNormalizedBlowup R p W q →
  ∃ (m : ℕ) (U : Fin m → XX.affineOpens) (t : ∀ i, Γ(XX, (U i).1)),
    (∀ i, IsDomain Γ(XX, (U i).1)) ∧
    (∀ i, ((U i).1 : Set XX) ∩ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime XX p = ∅) ∧
    (∀ i, ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).comap q).ideal (U i) = Ideal.span {t i}) ∧
    (∀ i, t i ∈ nonZeroDivisors Γ(XX, (U i).1)) ∧
    (∀ i, ((p : ℕ) : Γ(XX, (U i).1)) ∈ Ideal.span {t i}) ∧
    (∀ i, (((U i).1 : Set XX) ∩ ((((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).comap q).support : Set XX) \ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime XX p)).Nonempty) ∧
    (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).comap q).support : Set XX) \ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime XX p ⊆ ⋃ i, ((U i).1 : Set XX)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.ChartConditions
