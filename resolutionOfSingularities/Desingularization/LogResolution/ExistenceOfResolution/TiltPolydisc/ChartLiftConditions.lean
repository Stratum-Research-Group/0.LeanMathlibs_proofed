import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartLiftConditions
section
open NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsChartLiftOfUntiltPoint (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ K kb Kb : Type u) [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb]
    [Algebra kb Kb] [Algebra Λ (WittVector p O)] [Algebra kb O] : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V →
  ∀ (red : Λ →+* kb) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsReductionCompatible V red D →
    (∀ x : D.R, (x : K) ∈ P.R) → (∀ x : D.R, P.seminorm (x : K) ≤ 1) →
    0 < P.seminorm ((D.πR : D.R) : K) → P.seminorm ((D.πR : D.R) : K) < 1 →
    (∀ a : Λ, P.η ⟨((algebraMap Λ D.R a : D.R) : K), by simpa using ‹∀ x : D.R, (x : K) ∈ P.R› (algebraMap Λ D.R a)⟩ =
      algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ) (Ideal.Quotient.mk _ (algebraMap Λ (WittVector p O) a))) →
    ∃ j : D.S →+* WittVector p O, D.IsChartLiftOf V P j

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsChartFormOfTiltPoint (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ K kb Kb : Type u) [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb]
    [Algebra kb Kb] [Algebra Λ (WittVector p O)] [Algebra kb O] : Prop :=
  ∀ (red : Λ →+* kb) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (τP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsReductionCompatible V red D →
    ∀ (hR : ∀ x : D.Rb, (x : Kb) ∈ τP.R), (∀ x : D.Rb, τP.seminorm (x : Kb) ≤ 1) →
    0 < τP.seminorm ((D.πRb : D.Rb) : Kb) → τP.seminorm ((D.πRb : D.Rb) : Kb) < 1 →
    (∀ a : kb, τP.η ⟨((algebraMap kb D.Rb a : D.Rb) : Kb), hR _⟩ = algebraMap O (FractionRing O) (algebraMap kb O a)) →
    ∃ τ : D.S →+* O, D.IsChartTiltOf V τP τ

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartLiftConditions
