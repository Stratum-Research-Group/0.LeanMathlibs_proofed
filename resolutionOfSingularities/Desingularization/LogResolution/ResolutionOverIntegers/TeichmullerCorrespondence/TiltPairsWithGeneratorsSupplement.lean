import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTubes
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithGeneratorsSupplement
section
open NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
variable [Algebra Λ (WittVector p O)] [Algebra kb O]

end

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MemUntiltPolydisc {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j j' : S →+* WittVector p O) (ρ : Fin n → ℝ) : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j j' ∧ ∀ i, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C.equation p)) (j' (C.coord i) - j (C.coord i)) : ℝ) < ρ i * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C.equation p)) (j (C.logCoordOrOne i))
def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MemTiltPolydisc {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (τ τ' : S →+* O) (ρ : Fin n → ℝ) : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasSameCenter V τ τ' ∧ ∀ i, (V.v (τ' (C.coord i) - τ (C.coord i)) : ℝ) < ρ i * V.v (τ (C.logCoordOrOne i))

end

end Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithGeneratorsSupplement
