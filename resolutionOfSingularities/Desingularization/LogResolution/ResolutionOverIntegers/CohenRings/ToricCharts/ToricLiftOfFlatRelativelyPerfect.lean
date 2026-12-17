import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.ToricLiftOfRelativelyPerfect
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.PAdicLiftOfRelativelyPerfect
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.ReducednessOfRelativelyPerfect
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.FiniteFrobeniusEtaleMap
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricLiftRelativelyPerfect

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity

theorem existsToricLiftOfFlatRelativelyPerfect (p : ℕ) [Fact p.Prime] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsToricLiftOfFlatRelativelyPerfect.{u} p :=
  PAdicToricLift.existsToricLiftOfFlatRelativelyPerfect_of_existsPAdicLift p fun Q c hQ B _ _ _ _ _ hF hfl hrp => by
    have := RelativelyPerfectReduced.isReduced_of_flat_toricPolynomialRing_of_isRelativelyPerfect p Q c B hfl hrp
    obtain ⟨S, _, χ, y, ψ, h1, h2, h3, h4⟩ := TeichmullerLift.exists_torsionFree_adicComplete_lift_of_isRelativelyPerfect p Q c hQ.1 B hrp
    have h := FiniteFrobenius.exists_finite_frobenius_and_flat_formallyEtale_map p Q c B hF hfl hrp χ y ψ h3 h4
    exact ⟨S, inferInstance, χ, y, ψ, h1, h2, h.1, h.2, h3, h4⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricLiftRelativelyPerfect
