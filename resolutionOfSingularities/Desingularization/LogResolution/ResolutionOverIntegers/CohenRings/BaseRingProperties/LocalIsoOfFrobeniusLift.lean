import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.LocalIsoAtCenters
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.LogLiftChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.PointsOnCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.ChartMapData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.SeparableCompletion
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {n : ℕ} {S : Type u} [CommRing S] {b : Bool} {Co Cs : StrictLogChart p n S}
variable {κ ko Ko ks Ks : Type u} [Field κ] [CommRing ko] [Field Ko] [Algebra ko Ko] [CommRing ks] [Field Ks] [Algebra ks Ks]
  [FaithfulSMul ko Ko] [FaithfulSMul ks Ks] {so : DoubleChartSide p Co κ ko Ko} {ss : DoubleChartSide p Cs κ ks Ks}
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s₀ : Fin e → Λ}
  {t₀ : Fin m → Λ} {φ : Λ →+* Λ}

theorem existsLocalIsoAtCenters_of_frobeniusLiftBase (hB : FrobeniusLiftBase Λ p κ red s₀ t₀ φ) (hAC : MonicPolynomialsHaveRoots V) (hF1 : BoundedSeminormsArePullbacks V κ) (P : MatchedPair V b so ss)
    (hsep : b = true → CompletionSeparability.CompletionIsSeparable V b so ss) jo js Ro Rs (h : AreCorrespondingPoints V b Co Cs jo js) (ho : so.IsCenter V jo Ro) (hs : ss.IsCenter V js Rs)
    (hsnc : IsSncAt ss.boundaryIdeal Rs) : HasLocalIsoAtCenters V b so ss Ro Rs :=
  hasLocalIsoAtCenters_of_frobeniusLiftBase hB hAC hF1 P (doubleChartSide_hasCenters V ss) (fun _ sc => pointsCorrespond V sc hAC) (doubleChartSide_hasChartAtSncPoints ss) (doubleChartSide_hasUnitAwayRefinement ss) (existsChartMapData hB hAC hF1 P)
    (CompletionSeparability.chartMapsAreRegularLocalIso_of_completionIsSeparable V hB hAC hF1 P (doubleChartSide_hasCenters V so) hsep) jo js Ro Rs h ho hs hsnc

theorem isSncAtCenterOfCorresponding_of_frobeniusLiftBase (hB : FrobeniusLiftBase Λ p κ red s₀ t₀ φ) (hAC : MonicPolynomialsHaveRoots V) (hF1 : BoundedSeminormsArePullbacks V κ) (P : MatchedPair V b so ss)
    (hsep : b = true → CompletionSeparability.CompletionIsSeparable V b so ss) : IsSncAtCenterOfCorresponding V b so ss := isSncAtCenterOfCorresponding_of_existsLocalIsoAtCenters (existsLocalIsoAtCenters_of_frobeniusLiftBase hB hAC hF1 P hsep)

theorem existsSncCoordsWithEqualNorms_of_frobeniusLiftBase (hB : FrobeniusLiftBase Λ p κ red s₀ t₀ φ) (hAC : MonicPolynomialsHaveRoots V) (hF1 : BoundedSeminormsArePullbacks V κ) (P : MatchedPair V b so ss)
    (hsep : b = true → CompletionSeparability.CompletionIsSeparable V b so ss) : ExistsSncCoordsWithEqualNorms V b so ss :=
  existsSncCoordsWithEqualNorms_of_existsLocalIsoAtCenters hAC P (doubleChartSide_hasCenters V so) (doubleChartSide_hasCenters V ss) (fun _ sc => pointsCorrespond V sc hAC) (existsLocalIsoAtCenters_of_frobeniusLiftBase hB hAC hF1 P hsep)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
