import Foliation.AllRanks.Local.Slicing.SlicingLemmaAssembly
import Foliation.AllRanks.Local.Slicing.SecondGradingRelation
import Foliation.AllRanks.Local.Slicing.EnlargementTakingRoots
import Foliation.AllRanks.Local.Slicing.LocalIndEtaleOverBase
import Foliation.AllRanks.Local.Slicing.SliceEquation
import Foliation.AllRanks.Local.Slicing.DerivationAndFlowOnCompletion
import Foliation.AllRanks.Local.Slicing.SliceFromRemainingConjuncts
import Foliation.AllRanks.Local.Slicing.SliceDataFromParts
import Foliation.AllRanks.Local.Slicing.SliceChartSmallness

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def KummerIntersectionLocal : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (C : RationalChart D)
    (X : Derivation k E E) (al : Fin D.numBoundary → ℤ) (cg : Fin C.r → ℤ) (p0 : Fin C.c) (A1 : Subalgebra k E),
    SlicingHypotheses n ρ D C X al cg p0 → ChartPresentationFacts C A1 → InterAdjoinRootsIsLocal C

theorem slicingLemmaOfFreeStronglyGoodAtCentre_of_openSteps (henl : SliceHypothesesTransferToEnlargement k Ω) (hSL : KummerIntersectionLocal k Ω) (h6r : SliceRemainingConjuncts k Ω)
    (hVG : SliceLocalizationIsWeaklyVeryGood k Ω) (hGGR : FreeStronglyGoodOfUnitRescaling.{u} k) (h812 : SliceChartMonomialAndEmbedding k Ω)
    (h11 : LiftedParametersExist k Ω) (h12 : LiftedChartIsOfRationalType k Ω) (h13 : LiftedChartIsFreeStronglyGood k Ω)
    (hP1 : AffineChartModelExists k Ω) (hEps : ContinuousPointExtensionExists k Ω) (hU : SliceKummerCoordinatesUnitsAtCentre k Ω) (hMP : LowerRankListsExist k Ω) : SlicingLemmaOfFreeStronglyGoodAtCentre k Ω :=
  slicingLemmaOfFreeStronglyGoodAtCentre_of_steps k Ω (secondGradingRelation_holds k Ω) (boundaryRoots_mem_after_enlarge_holds k Ω) henl (chartIndEtaleLocalOverBase_of_forall_interAdjoinRootsIsLocal k Ω hSL)
    (sliceEquation_holds k Ω) (derivationAndFlowOnCompletion_holds k Ω) (sliceLemma_of_sliceRemainingConjuncts k Ω h6r)
    (sliceData_of_weakGoodness_of_stronglyGoodRenaming (derivationAndFlowOnCompletion_holds k Ω) (sliceLemma_of_sliceRemainingConjuncts k Ω h6r) hVG hGGR)
    (sliceChartLift_of_parts k Ω h812 (sliceChartSmallnessClause k Ω)) h11 h12 h13 hP1 hEps hU hMP

theorem slicingLemma_of_openSteps (henl : SliceHypothesesTransferToEnlargement k Ω) (hSL : KummerIntersectionLocal k Ω) (h6r : SliceRemainingConjuncts k Ω)
    (hVG : SliceLocalizationIsWeaklyVeryGood k Ω) (hGGR : FreeStronglyGoodOfUnitRescaling.{u} k) (h812 : SliceChartMonomialAndEmbedding k Ω)
    (h11 : LiftedParametersExist k Ω) (h12 : LiftedChartIsOfRationalType k Ω) (h13 : LiftedChartIsFreeStronglyGood k Ω)
    (hP1 : AffineChartModelExists k Ω) (hEps : ContinuousPointExtensionExists k Ω) (hU : SliceKummerCoordinatesUnitsAtCentre k Ω) (hMP : LowerRankListsExist k Ω) (hT : TowerChartGG k Ω) : SlicingLemma k Ω :=
  slicingLemma_of_core_towerChartGG k Ω (slicingLemmaOfFreeStronglyGoodAtCentre_of_openSteps k Ω henl hSL h6r hVG hGGR h812 h11 h12 h13 hP1 hEps hU hMP) hT

end Foliation.AllRanks.Local.Slicing
