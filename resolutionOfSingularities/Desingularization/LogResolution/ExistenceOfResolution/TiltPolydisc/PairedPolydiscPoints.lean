import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MatchedPolynomialConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithGeneratorsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PairedPolydiscPoints
section
open NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPolydiscPointsArePaired (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V →
  ∀ (K Kb : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
    (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (Tb : Finset Kb) (ρ : Fin D.n → ℝ) (τP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (τ : D.S →+* O),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.Rb → (∀ f ∈ Tb, f ∈ D.Rb) → (∃ f ∈ Tb, f ≠ 0) → D.IsChartTiltOf V τP τ → (∀ i, 0 < ρ i ∧ ρ i ≤ 1) →
    (∀ τQ τ', D.IsChartTiltOf V τQ τ' → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MemTiltPolydisc (V := V) D.C τ τ' ρ → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltMaxNorm τQ Tb = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltMaxNorm τP Tb) →
    ∀ τQ τ', D.IsChartTiltOf V τQ τ' → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MemTiltPolydisc (V := V) D.C τ τ' ρ → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltReesCondition D.Rb Tb τP τQ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltReesCondition D.Rb Tb τQ τP

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PairedPolydiscPoints
