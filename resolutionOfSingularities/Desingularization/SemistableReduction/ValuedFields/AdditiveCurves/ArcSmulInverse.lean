import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SeparableLocalUniformization
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.IntegralOfBoundedCoeffs
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.AlgebraicValuationBound
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ArcAction
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.InversionInvariance
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.RankOneLocalUniformization
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.TateAlgebra
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.Amalgamation
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.MaximalImmediateExtension
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.IntegralDegreeBound
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.Fibrations
universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.Slices
variable {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]

include p in
theorem isNowhereDense : AmbientSpaces k fun Ω _ _ w => Thin k Ω w := fun Ω _ _ _ w L hL =>
  have hw : ValuedFieldExtensions.trivialValuation k Ω w := Or.inr hL.2.1
  exists_valuation_bound_algebraic hw (ValuedFieldExtensions.AlgebraicallyClosedValuedField.isHenselian_of_isAlgebraicallyClosed p hw) L hL

include p in
theorem smul_of_arc : ArcToAction k := exists_action_of_arc (exists_open_ball p) (taylor_expansion p)

theorem lift_unique (h : HullDynamics.universalExtension.{u}) : AlgebraicApproximation.universalExtension.{u} :=
  fun P _ _ hP => h P ⟨hP.1, hP.2, hP.3⟩

theorem inv_mem_of (h : HullDynamics.universalExtension.{u}) : InvariantUnderInversion k p :=
  invariantUnderInversion (fun _ _ _ _ _ hw => ValuedFieldExtensions.AlgebraicallyClosedValuedField.isAlgebraicallyClosed_residueField p hw) (lift_unique h)

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.Slices
