import Desingularization.SemistableReduction.ValuedFields.EndomorphismFiniteness.AlgebraicTransfer
universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm

theorem endomorphism_finite {p : ℕ} [Fact p.Prime] (h3 : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.SemistableReductionDimThree.{u} p) (hEndomorphismAlgebra : endomorphismAlgebra.{u} p)
    (hTraceOfWound : traceOfWound.{u} p) (hPB : PullbackProperties.{u} p) (hB : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.BestApproximation.{u}) : IsFiniteEndomorphism.{u} p :=
  EndomorphismFiniteness.endomorphism_finite_of h3 hEndomorphismAlgebra hTraceOfWound hPB hB EndomorphismFiniteness.isAlgebraic

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm
