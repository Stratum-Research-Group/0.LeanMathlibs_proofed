import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GaussLaurentHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogLiftAndIntegerChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LaurentGenericPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem laurentGaussNormEqSupOpenPolydisc_of_gaussNormEqSup (V : PerfectCompleteValuation p O) (n : ℕ) (hB : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormEqSupOnOpenPolydisc V n) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm.LaurentGaussNormEqSupOpenPolydisc V n :=
  fun π₀ ρ h l F hπ hρ hρ1 => hB π₀ ρ h l F hπ hρ hρ1

theorem existsGenericPolydiscPointLaurent_of_existsGenericPoint (V : PerfectCompleteValuation p O) (n : ℕ) (hB : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ExistsGenericPointLaurent V n) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm.ExistsGenericPolydiscPointLaurent V n := by
  intro π₀ ρ h ι l Fs hπ hρ hρ1 hcard
  obtain ⟨ε, ψ, γ, hb, hr, hv⟩ := hB π₀ ρ h l ι Fs hπ hρ hρ1 hcard
  exact ⟨(ε, ψ, γ), hb, hr, fun i => hv i⟩

theorem existsGenericPolydiscPointLaurent (V : PerfectCompleteValuation p O) (n : ℕ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm.ExistsGenericPolydiscPointLaurent V n :=
  existsGenericPolydiscPointLaurent_of_existsGenericPoint V n (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.existsGenericPointLaurent V n)
end

variable {k : Type u} [CommRing k] [IsLocalRing k]

theorem gaussLaurentHypotheses_of_gaussNormEqSupOnOpenPolydisc (hE : ClosedMovesArePolydiscPoints k)
    (hO : ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
      (n : ℕ), Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormEqSupOnOpenPolydisc V n) : GaussLaurentHypotheses k where
  eval := hE
  gl := fun _ _ _ _ _ _ V n => Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.gaussNormLaurentIsLUB V n
  glo := fun p _ O _ _ _ V n => laurentGaussNormEqSupOpenPolydisc_of_gaussNormEqSup V n (hO p O V n)
  gen := fun _ _ _ _ _ _ V n => existsGenericPolydiscPointLaurent V n

theorem gaussLaurentHypotheses_of_closedMovesArePolydiscPoints (hE : ClosedMovesArePolydiscPoints k) : GaussLaurentHypotheses k :=
  gaussLaurentHypotheses_of_gaussNormEqSupOnOpenPolydisc hE fun _ _ _ _ _ _ V n => Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.gaussNormEqSupOnOpenPolydisc V n

theorem supClosedMovesLe_of_closedMovesArePolydiscPoints (hE : ClosedMovesArePolydiscPoints k) : SupClosedMovesLeSupOpenMoves k := supClosedMovesLeSupOpenMoves (gaussLaurentHypotheses_of_closedMovesArePolydiscPoints hE)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm
