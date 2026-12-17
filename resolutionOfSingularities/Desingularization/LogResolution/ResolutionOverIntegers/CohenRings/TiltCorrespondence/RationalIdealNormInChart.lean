import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.AffineSupremumFromTilt
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  NNReal
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.rationalIdealNormTransferInChart {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (V : PerfectCompleteValuation p O) (Λ K kb Kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K] [Field kb]
    [CharP kb p] [Field Kb] [Algebra kb Kb] {red₀ : Λ →+* kb} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ}
    {φ : Λ →+* Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red₀ s t φ) (hN : UntiltNormIsValuation V)
    (hUp : ∀ (n : ℕ) (S : Type u) [CommRing S], UntiltNormPowEqTiltNorm V n S)
    (hDown : ∀ (n : ℕ) (S : Type u) [CommRing S], ExistsSplitPolynomialApproximatingTilts V n S)
    (hTL : ∀ (n : ℕ) (S : Type u) [CommRing S], ExistsUniqueTeichmullerLift (p := p) (O := O) n S)
    (hTeichmullerLiftIsChartLift : ∀ (n : ℕ) (S : Type u) [CommRing S], TeichmullerLiftIsChartLift V n S)
    (hCB : ∀ (n : ℕ) (S : Type u) [CommRing S], CorrespondenceIffNearTeichmullerLift V n S)
    (hUL : ExistsUntiltPointOfLiftOfBoundaryParameters V Λ K kb Kb hB) (hTP : ExistsTiltPointOfChartPoint V Λ K kb Kb) :
    RationalIdealNormTransferInChart V Λ K kb Kb hB := by
  intro hAC _red D G Gb M _hred _hRC hG hM _hball
  exact ⟨RationalIdealNormTransferInChart.exists_tiltAffineRing_sup_of_exists_affineRing_sup V hB hN hUp hTL hTeichmullerLiftIsChartLift hCB hUL hAC D G Gb M hG hM,
    RationalIdealNormTransferInChart.exists_affineRing_sup_of_exists_tiltAffineRing_sup V hN hDown hCB hTP hAC D G Gb M hG hM⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
