import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleChartsSupplement
section
open NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
variable [Algebra Λ (WittVector p O)] [Algebra kb O]

end

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ K kb Kb : Type u) [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb]
    [Algebra kb Kb] [Algebra Λ (WittVector p O)] [Algebra kb O] : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V →
  ∀ (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (j : D.S →+* WittVector p O) (τ₀ : Fin D.n → O),
    (∀ a : Λ, j (D.algΛ a) = algebraMap Λ (WittVector p O) a) →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V D.C j τ₀ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (D.C.equation p)) →
    ∃ P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K, D.IsChartLiftOf V P j

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ K kb Kb : Type u) [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb]
    [Algebra kb Kb] [Algebra Λ (WittVector p O)] [Algebra kb O] : Prop :=
  ∀ (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (τ : D.S →+* O),
    (∀ (a : kb) (s : D.S), Ideal.Quotient.mk _ s = D.algkb a → τ s = algebraMap kb O a) → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V D.C τ → ∃ τP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb, D.IsChartTiltOf V τP τ

end

end Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleChartsSupplement
