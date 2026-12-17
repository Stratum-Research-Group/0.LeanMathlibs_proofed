import Desingularization.WeakFactorization.Fans.FromComponents
import Desingularization.WeakFactorization.Fans.VerticalProjection
import Desingularization.WeakFactorization.Fans.SliceConstancy
import Desingularization.WeakFactorization.Fans.SliceEnds
import Desingularization.WeakFactorization.Fans.SliceRegularity
import Desingularization.WeakFactorization.Fans.StarSubdivisionProjective
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.Fans
open Desingularization.WeakFactorization

theorem toric_weak_factorization_of_cobordism_desingularization_wall_crossing (h1 : CobordismOfProjective) (h2 : HasProjectionDesingularization) (h3 : GenericFunctionExists) (hX : SliceIsRegularFan → WallCrossingIsMove) :
    ToricWeakFactorization := by
  exact toric_weak_factorization_of_components h1 h2 h3 slice_isRegularFan slice_ends
    slice_constant_between_walls finite_wall_values hX

end Desingularization.WeakFactorization.Fans
