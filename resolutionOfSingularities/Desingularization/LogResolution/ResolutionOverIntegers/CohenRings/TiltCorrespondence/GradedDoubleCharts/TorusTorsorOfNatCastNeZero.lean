import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.TorusTorsorWithLogCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTorsorWithMonomialBoundaryNoetherian
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

variable {p : ℕ} [Fact p.Prime]

theorem existsTorusTorsorWithLogCharts_of_strictChartOfNatCastNeZero (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] {κ : Type u} [Field κ]
    [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ)
    (hb : ChartAxioms Λ) (hv : VarietyProperties Λ) (hg : GradingProperties Λ) (hm : ModelProperties Λ) (hD : ExistsBoundaryDivisorData Λ) (hL : LaurentChartProperties Λ)
    (hA : TorusTorsorIsAffine Λ) (hP : TorusCoordsSpanDistinctPrimes Λ) (hG : GradingExtendsToTorusTorsor Λ) (hZP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductFormOverChart Λ hB)
    (hZC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsGradedStrictChartOfNatCastNeZero Λ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTorusTorsorWithLogCharts Λ hB :=
  existsTorusTorsorWithLogCharts_of_torsorProductFormOverChart Λ hB hb hv hg hm hD hL hA hP hG hZP hZC

theorem existsTorusTorsorWithLogCharts_of_natCastNeZero (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] {κ : Type u} [Field κ]
    [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ)
    (hb : ChartAxioms Λ) (hv : VarietyProperties Λ) (hg : GradingProperties Λ) (hm : ModelProperties Λ) (hD : ExistsBoundaryDivisorData Λ) (hL : LaurentChartProperties Λ)
    (hA : TorusTorsorIsAffine Λ) (hP : TorusCoordsSpanDistinctPrimes Λ) (hZP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductFormOverChart Λ hB)
    (hZC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsGradedStrictChartOfNatCastNeZero Λ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTorusTorsorWithLogCharts Λ hB :=
  existsTorusTorsorWithLogCharts_of_strictChartOfNatCastNeZero Λ hB hb hv hg hm hD hL hA hP (gradingExtendsToTorusTorsor Λ) hZP hZC

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
