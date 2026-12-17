import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToricChartAssumptions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.DescentOfFiniteNormalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullChart
universe u
variable (k : Type u) [CommRing k] [IsLocalRing k]

theorem torsorLift_of_frobeniusLiftBase {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {e m : ℕ} {s : Fin e → k}
    {t : Fin m → k} {φ : k →+* k} (hB : FrobeniusLiftBase k p κ red s t φ) (hFN : FiniteNormalization k) : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.TubeLiftsToTorsor k :=
  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.TorsorBlowupLifting.tubeLiftsToTorsor k (BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hB) (BlowupFoundationsOfFrobeniusLift.varietyProperties k hB) (BlowupFoundationsOfFrobeniusLift.modelProperties k hB hFN) (BlowupFoundationsOfFrobeniusLift.valuativePointProperties k hB)
    (RadiusTorsor.radiusTorsorChartsCover_of_gradingProperties (BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hB) (BlowupFoundationsOfFrobeniusLift.gradingProperties k hB))

theorem descent_of_frobeniusLiftBase {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {e m : ℕ} {s : Fin e → k}
    {t : Fin m → k} {φ : k →+* k} (hB : FrobeniusLiftBase k p κ red s t φ) (hFN : FiniteNormalization k) (hT : ToricChartAssumptions k) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TorsorBlowupDescendsToLogBlowup k t :=
  torsorBlowupDescendsToLogBlowup_of_finiteNormalization k hFN hT p κ red e m s t φ hB hB.p_mem_maximalIdeal

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.DescentOfFiniteNormalization
