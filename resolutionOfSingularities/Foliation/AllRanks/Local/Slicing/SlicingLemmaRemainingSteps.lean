import Foliation.AllRanks.Local.Slicing.SlicingLemmaFromOpenSteps
import Foliation.AllRanks.Local.Slicing.ContinuousPointExtension
import Foliation.AllRanks.Local.Slicing.SliceUnitsAtCentre
import Foliation.AllRanks.Local.Slicing.LowerRankListsExistence
import Foliation.AllRanks.Local.Slicing.AffineChartModel

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem slicingLemmaOfFreeStronglyGoodAtCentre_of_remainingSteps (henl : SliceHypothesesTransferToEnlargement k Ω) (hSL : KummerIntersectionLocal k Ω) (h6r : SliceRemainingConjuncts k Ω)
    (hVG : SliceLocalizationIsWeaklyVeryGood k Ω) (hGGR : FreeStronglyGoodOfUnitRescaling.{u} k) (h812 : SliceChartMonomialAndEmbedding k Ω)
    (h11 : LiftedParametersExist k Ω) (h12 : LiftedChartIsOfRationalType k Ω) (h13 : LiftedChartIsFreeStronglyGood k Ω) (hP1 : AffineChartModelExists k Ω) : SlicingLemmaOfFreeStronglyGoodAtCentre k Ω :=
  slicingLemmaOfFreeStronglyGoodAtCentre_of_openSteps k Ω henl hSL h6r hVG hGGR h812 h11 h12 h13 hP1 continuousPointExtensionExists sliceKummerCoordinatesUnitsAtCentre
    (lowerRankListsExist_of_sliceProperties (sliceLemma_of_sliceRemainingConjuncts k Ω h6r))

theorem slicingLemma_of_remainingSteps (henl : SliceHypothesesTransferToEnlargement k Ω) (hSL : KummerIntersectionLocal k Ω) (h6r : SliceRemainingConjuncts k Ω)
    (hVG : SliceLocalizationIsWeaklyVeryGood k Ω) (hGGR : FreeStronglyGoodOfUnitRescaling.{u} k) (h812 : SliceChartMonomialAndEmbedding k Ω)
    (h11 : LiftedParametersExist k Ω) (h12 : LiftedChartIsOfRationalType k Ω) (h13 : LiftedChartIsFreeStronglyGood k Ω) (hP1 : AffineChartModelExists k Ω) (hT : TowerChartGG k Ω) :
    SlicingLemma k Ω :=
  slicingLemma_of_core_towerChartGG k Ω (slicingLemmaOfFreeStronglyGoodAtCentre_of_remainingSteps k Ω henl hSL h6r hVG hGGR h812 h11 h12 h13 hP1) hT

theorem slicingLemmaOfFreeStronglyGoodAtCentre_of_framelessAffineModel (henl : SliceHypothesesTransferToEnlargement k Ω) (hSL : KummerIntersectionLocal k Ω) (h6r : SliceRemainingConjuncts k Ω)
    (hVG : SliceLocalizationIsWeaklyVeryGood k Ω) (hGGR : FreeStronglyGoodOfUnitRescaling.{u} k) (h812 : SliceChartMonomialAndEmbedding k Ω)
    (h11 : LiftedParametersExist k Ω) (h12 : LiftedChartIsOfRationalType k Ω) (h13 : LiftedChartIsFreeStronglyGood k Ω)
    (hL1 : ∀ n ρ : ℕ, TowerCharts.ExistsChartWithoutFrameWithoutDensity.{u} n ρ) : SlicingLemmaOfFreeStronglyGoodAtCentre k Ω :=
  slicingLemmaOfFreeStronglyGoodAtCentre_of_remainingSteps k Ω henl hSL h6r hVG hGGR h812 h11 h12 h13 (affineChartModelExists_of_framelessAffineModel hL1)

theorem slicingLemma_of_framelessAffineModel (henl : SliceHypothesesTransferToEnlargement k Ω) (hSL : KummerIntersectionLocal k Ω) (h6r : SliceRemainingConjuncts k Ω)
    (hVG : SliceLocalizationIsWeaklyVeryGood k Ω) (hGGR : FreeStronglyGoodOfUnitRescaling.{u} k) (h812 : SliceChartMonomialAndEmbedding k Ω)
    (h11 : LiftedParametersExist k Ω) (h12 : LiftedChartIsOfRationalType k Ω) (h13 : LiftedChartIsFreeStronglyGood k Ω)
    (hL1 : ∀ n ρ : ℕ, TowerCharts.ExistsChartWithoutFrameWithoutDensity.{u} n ρ) (hT : TowerChartGG k Ω) : SlicingLemma k Ω :=
  slicingLemma_of_core_towerChartGG k Ω (slicingLemmaOfFreeStronglyGoodAtCentre_of_framelessAffineModel k Ω henl hSL h6r hVG hGGR h812 h11 h12 h13 hL1) hT

end Foliation.AllRanks.Local.Slicing
