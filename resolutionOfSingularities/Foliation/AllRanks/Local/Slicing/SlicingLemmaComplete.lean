import Foliation.AllRanks.Local.Slicing.SlicingLemmaRemainingSteps
import Foliation.AllRanks.Local.Slicing.TowerChartGGFromGradedCover

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem slicingLemma_of_framelessAffineModel_gradedCoverRegularGG (henl : SliceHypothesesTransferToEnlargement k Ω) (hSL : KummerIntersectionLocal k Ω) (h6r : SliceRemainingConjuncts k Ω)
    (hVG : SliceLocalizationIsWeaklyVeryGood k Ω) (hGGR : FreeStronglyGoodOfUnitRescaling.{u} k) (h812 : SliceChartMonomialAndEmbedding k Ω)
    (h11 : LiftedParametersExist k Ω) (h12 : LiftedChartIsOfRationalType k Ω) (h13 : LiftedChartIsFreeStronglyGood k Ω)
    (hL1 : ∀ n ρ : ℕ, TowerCharts.ExistsChartWithoutFrameWithoutDensity.{u} n ρ) (h31 : LieAlgebroid.TangentModuleGradedFree.{u}) : SlicingLemma k Ω :=
  slicingLemma_of_framelessAffineModel k Ω henl hSL h6r hVG hGGR h812 h11 h12 h13 hL1 (towerChartGG_of_gradedCoverRegularGG h31)

end Foliation.AllRanks.Local.Slicing
