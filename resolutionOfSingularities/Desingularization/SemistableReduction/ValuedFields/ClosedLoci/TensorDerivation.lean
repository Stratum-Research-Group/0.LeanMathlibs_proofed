import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.HigherDerivation
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.AdaptedBases
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.GenericTensor

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {n m' : ℕ}
  (T : E →+* MvPowerSeries (Fin n ⊕ Fin m') E)

noncomputable def jacobianTensor (t : Fin n → E) : Matrix (Fin n) (Fin n) E :=
  Matrix.of fun i l => coeff (Finsupp.single (Sum.inl l) 1) (T (t i))

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.GenericTensor
