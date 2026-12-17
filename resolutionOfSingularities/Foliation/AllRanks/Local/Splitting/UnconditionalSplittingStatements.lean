import Foliation.AllRanks.Local.Splitting.StarConditionCriterion
import Foliation.AllRanks.Local.Splitting.SplittingSubmodules
import Foliation.AllRanks.Local.Splitting.TraceLatticeChange
import Foliation.AllRanks.Local.Splitting.LatticeInterSubspace
import Foliation.AllRanks.Local.Splitting.ScaledCompanionBasis
import Foliation.AllRanks.Local.Splitting.AdjointBasisAssembly
import Foliation.AllRanks.Local.Splitting.SplittingTransport
import Foliation.AllRanks.Local.Splitting.CyclicSlopeAbovePhi
import Foliation.AllRanks.Local.Splitting.FlatModuleDecomposition

universe u

namespace Foliation.AllRanks.Local.Splitting

open Curves.Local.Derivations Curves.Local.ThickTowers GoodLocus

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem bothConnMatricesAboveAnchorOrder_iff_anchorOrder_lt_tauSeminorm (K : IntermediateField k Ω) (F : MonomialFrame K) : StarConditionIffPhiLtTau K F :=
  bothConnMatricesAboveAnchorOrder_iff_of_trace_lemmas K F (latticeInterSubspace_basis Ω) (traceChangeOfBasis k Ω) (connMatrixValueGtOfLattice k Ω) (scaledCompanionBasisIsBasis_properties K F)

theorem residueSplitting_parts_isNablaStable (K : IntermediateField k Ω) (F : MonomialFrame K) : ResidueSplittingSubmodules K F :=
  residueSplittingSubmodules_of_latticeSummand K F (latticeInterSubspace_basis Ω) (adjointBasisValueGt K F)

theorem existsUnique_residueSplitting (K : IntermediateField k Ω) (F : MonomialFrame K) : UniqueResidueSplitting K F :=
  uniqueResidueSplitting_of_latticeSummand K F (latticeInterSubspace_basis Ω)

theorem anchorOrder_lt_cyclicSlope_of_stable (K : IntermediateField k Ω) (F : MonomialFrame K) : CyclicLevelGtPhi K F :=
  anchorOrder_lt_cyclicSlope_of_trace_lemmas K F (latticeInterSubspace_basis Ω) (traceChangeOfBasis k Ω) (connMatrixValueGtOfLattice k Ω) (scaledCompanionBasisIsBasis_integral_of_isAdmissibleLevel K F)

theorem exists_turrittinDecomp (K : IntermediateField k Ω) (F : MonomialFrame K) : FlatModuleDecomposes K F :=
  flatModuleDecomposes_of_splitting K F (traceChangeOfBasis k Ω) (scaledCompanionBasisIsBasis_integral_of_isAdmissibleLevel K F) (existsUnique_residueSplitting K F) (residueSplitting_parts_isNablaStable K F)

end Foliation.AllRanks.Local.Splitting
