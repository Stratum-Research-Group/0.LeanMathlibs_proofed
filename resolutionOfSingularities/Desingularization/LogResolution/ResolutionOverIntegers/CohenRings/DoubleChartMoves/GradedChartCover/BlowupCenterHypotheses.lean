import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.BallPointChartHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.NormalizedBlowupDefs
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.GradedChartsAtPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.MoveNormalFormConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BlowupChartAtCenter

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading NNReal

open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (prodAffineSpace productBoundaryIdeal)
open Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupCharts (NormalizedBlowupChartLocalization)
universe u

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BlowupChartAtCenter.ExistsLocalCenterOfUntiltPoint (k : Type u) [CommRing k] [IsLocalRing k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K']
  [Algebra k K'] [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] {mt : ℕ} {tt : Fin mt → k} (F₀ : InvertibleBoundaryVariety k K 0 p tt)
  (κ : Type u) [Field κ] [CharP κ p] (N : ℕ) {l : ℕ} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace k K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O) , Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.StandardPointConstructionHyp k p κ K K' F₀ N X' V O Vp →
  ∀ R (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R) (P₁ : UntiltPoint Vp k K' tt) (j₁ : D.c.S →+* WittVector p O) (τ₁ : Fin D.c.n → O),
    P₁ ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F V → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift D.c (AlgHom.id k K') P₁ j₁ τ₁ →
    ∃ R1 ∈ X'.F.X, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P₁ R1 ∧ IsLocalSubalgebra R1 ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' D.cB ≤ R1

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BlowupChartAtCenter.ExistsNormalizedBlowupChartAtCenter (k : Type u) [CommRing k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K']
  [Algebra k K'] [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] {mt : ℕ} {tt : Fin mt → k} (F₀ : InvertibleBoundaryVariety k K 0 p tt)
  {l : ℕ} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K') (cB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p F₀.π F₀.X) (R1 : Subalgebra k K'), R1 ∈ X'.F.X → IsLocalSubalgebra R1 →
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' cB ≤ R1 →
  ∃ (I : IdealSheaf k K') (R0 : Subalgebra k K') (r : ℕ) (g : Fin (r + 1) → K') (j : K'),
    R0 ∈ prodAffineSpace F₀.X X'.v ∧ Dominates R1 R0 ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' cB ≤ R0 ∧ (R0 : Set K') ⊆ fractionsWithDenominatorIn (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' cB : Set K') {x | IsUnitIn R0 x} ∧
    (∀ i, g i ∈ I R0 ∧ g i ∈ boundaryMonoid (productBoundaryIdeal F₀.X F₀.π X'.v) R0) ∧ I R0 = spanIn R0 (Set.range g) ∧
    j ∈ I R0 ∧ j ≠ 0 ∧ R1 ∈ spec (normalization (Algebra.adjoin k ((R0 : Set K') ∪ (fun f => f / j) '' I R0)))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BlowupChartAtCenter.BoundaryMonoidUnitMonomialForm (k : Type u) [CommRing k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K']
  [Algebra k K'] [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] {mt : ℕ} {tt : Fin mt → k} (F₀ : InvertibleBoundaryVariety k K 0 p tt)
  {l : ℕ} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K') (cB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p F₀.π F₀.X) (R0 : Subalgebra k K'),
  R0 ∈ prodAffineSpace F₀.X X'.v → IsLocalSubalgebra R0 → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' cB ≤ R0 → (R0 : Set K') ⊆ fractionsWithDenominatorIn (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' cB : Set K') {x | IsUnitIn R0 x} →
  ∀ m ∈ boundaryMonoid (productBoundaryIdeal F₀.X F₀.π X'.v) R0, ∃ (w c : K') (e : Fin cB.n → ℕ) (b : Fin l → ℕ),
    w ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' cB ∧ IsUnitIn R0 w ∧ c ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' cB ∧ IsUnitIn R0 c ∧ (∀ i ∉ cB.C.xs, e i = 0) ∧
    m * c = w * (algebraMap K K' ((∏ i, cB.xA i ^ e i : cB.A) : K) * ∏ a, X'.v a ^ b a)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BlowupChartAtCenter.ExistsNormalChartAtCenter (k : Type u) [CommRing k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K']
  [Algebra k K'] [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] {mt : ℕ} {tt : Fin mt → k} (F₀ : InvertibleBoundaryVariety k K 0 p tt)
  {l : ℕ} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K') (cB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p F₀.π F₀.X) (R1 : Subalgebra k K'), R1 ∈ X'.F.X →
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' cB ≤ R1 → ∃ A : Subalgebra k K', Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ spec A ⊆ X'.F.X ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' cB ≤ A ∧ R1 ∈ spec A

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BlowupChartAtCenter.BlowupGeometryOfLocalHyps (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) : Prop :=
  ExistsLocalCenterOfUntiltPoint Λ → ExistsNormalizedBlowupChartAtCenter Λ → BoundaryMonoidUnitMonomialForm Λ → NormalizedBlowupChartLocalization Λ → ExistsNormalChartAtCenter Λ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ExistsNormalizedBlowupChartAtCenter Λ p κ red s t φ

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BlowupChartAtCenter
