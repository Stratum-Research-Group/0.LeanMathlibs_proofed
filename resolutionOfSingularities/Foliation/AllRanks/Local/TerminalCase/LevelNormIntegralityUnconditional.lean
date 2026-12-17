import Foliation.AllRanks.Local.TerminalCase.LevelGaloisInvariance
import Foliation.AllRanks.Local.Splitting.ScaledCompanionBasis

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations SplittingOperator Local.Statement TerminalCase Splitting Statement

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem connection_level_ge_tau (K : IntermediateField k Ω) (F : MonomialFrame K) : ConnectionBasisBoundedByNorm K F :=
  connection_level_ge_tau_of_valuation_bounds K F (scaledCompanionBasisIsBasis_properties K F) (exists_basis_entriesValueGe_minEigenvalueVal K F)

theorem tau_invariant (K : IntermediateField k Ω) (F : MonomialFrame K) : DerivNormInvariant K F :=
  tau_invariant_of_valuation_bounds K F (scaledCompanionBasisIsBasis_properties K F) (exists_basis_entriesValueGe_minEigenvalueVal K F)

end Foliation.AllRanks.Local.TerminalCase
