import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ArcSmulInverse
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.FiberSlice
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ValuedFieldExample
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.CoefficientBound
universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves
variable {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]

include p in
theorem Slices.exists_star : ExistsAlmostIterativeSubalgebra k := existsAlmostIterativeSubalgebra_of_adaptedBasis_of_taylorExpansion (Slices.exists_open_ball p) (Slices.taylor_expansion p)

include p in
theorem Slices.coeff : AmbientSpaces k fun Ω _ _ w => CoefficientCondition k Ω w := fun Ω _ _ _ w L hL =>
  have hw : ValuedFieldExtensions.trivialValuation k Ω w := Or.inr hL.2.1
  coeff_bound hw (Slices.exists_open_ball p) (ValuedFieldExtensions.AlgebraicallyClosedValuedField.derivation_extend hw) (ValuedFieldExtensions.AlgebraicallyClosedValuedField.isHenselian_iff_exists_root hw) L hL

include p in
theorem Slices.slice : AmbientSpaces k fun Ω _ _ w => Slice k Ω w := fun Ω _ _ _ w =>
  fiberSlice_of k Ω w (Slices.exists_star p) (Slices.div_mem p) (Slices.coeff p Ω w) (Slices.glue_restrict Ω w)

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves
