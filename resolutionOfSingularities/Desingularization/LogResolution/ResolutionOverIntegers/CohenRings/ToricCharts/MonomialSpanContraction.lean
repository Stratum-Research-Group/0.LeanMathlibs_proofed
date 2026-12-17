import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.BoundaryMonoidSpanContraction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ClassSumBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToricChartAxioms
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialContraction Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood
universe u

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {ee m : ℕ} {sb : Fin ee → Λ} {t : Fin m → Λ} {ph : Λ →+* Λ}

theorem contractMonomialSpanOfBlowup_of_classSumNotMem (hW : FrobeniusLiftBase Λ p κ red sb t ph) (hB : ChartAxioms Λ) (hVar : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hN : NormalizedBlowupProperties Λ)
    (hE : ExistsToricChartOfPrincipal Λ) (hToricBaseChange : ToricChartBaseChange Λ) (hM : ToricChartMonomialProperties Λ) (hCU : ClassSumNotMemNonunitMonomialIdeal Λ) : ContractMonomialSpanOfBlowup Λ t := by
  intro K _ _ _ X π₀ V J p' hp' hpu hpX htX hG hJ hJm R hR hPS R' hR' hRR' M hM'
  obtain rfl := (ToricChartStructure.eq_of_prime_of_not_isUnit_natCast hW hp' hpu).symm
  refine Set.Subset.antisymm ?_ (spanIn_contraction_subset hRR' M _)
  rintro g ⟨hgR, hgM⟩
  exact MonomialSpanContraction.mem_spanIn_boundaryMonoid_of_mem_spanIn_normalizedBlowup hW hB hVar hI hN hE hToricBaseChange hM (MonomialSpanContraction.reducedExpansionContraction_of_toricChartMonomial hCU hM) hpu hpX htX hG hJ hJm hR
    hPS hR' hRR' hM' hgR hgM

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization
