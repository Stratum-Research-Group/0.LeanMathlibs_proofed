import Desingularization.WeakFactorization.Fans.MoveSequences
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.Fans
open Desingularization.WeakFactorization

theorem toric_weak_factorization_of_components (h1 : CobordismOfProjective) (h2 : HasProjectionDesingularization) (h3 : GenericFunctionExists) (hS : SliceIsRegularFan) (hE : ExtremeSlicesAreEnds)
    (hC : SliceConstantBetweenWalls) (hW : WallsFinite) (hX : SliceIsRegularFan → WallCrossingIsMove) : ToricWeakFactorization := by
  exact toricWeakFactorization_of h1 h2 h3 (moveSequence_of_slices hS hE hC hW (hX hS))
    exists_starSequence_of_moveSequence projOver_self

end Desingularization.WeakFactorization.Fans
