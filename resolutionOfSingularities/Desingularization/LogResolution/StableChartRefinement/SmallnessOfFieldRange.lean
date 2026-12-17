import Desingularization.LogResolution.StableChartRefinement.GaussCloseTransition
import Desingularization.LogResolution.StableChartRefinement.ThetaPushHenselization
import Desingularization.LogResolution.StableChartRefinement.GaussTupleIsometryExtension
import Desingularization.LogResolution.StableChartRefinement.AppendExponents
import Desingularization.LogResolution.StableChartRefinement.FamilyParamsGaussTuple
import Desingularization.LogResolution.StableChartRefinement.NormValuationCompleteness
import Desingularization.LogResolution.StableChartRefinement.FlowFamilyConstruction
import Desingularization.LogResolution.StableChartRefinement.CoordinateTuple
import Desingularization.LogResolution.StableChartRefinement.FieldRangeEquiv
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.UniformNearness
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.PushedFamilies.ThetaPush

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem isSmall_fieldRange_embedding (Y : PushedValuation X) : IsSmall Y.Q.fieldRange := (X.isSmall.adjoinTuple _).fieldRange Y.Q

theorem isSmall_adjoinTuple_sup_fieldRange (Y : PushedValuation X) :
    IsSmall (adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange : IntermediateField k Ω) :=
  ((X.isSmall.adjoinTuple _).adjoinTuple _).sup (isSmall_fieldRange_embedding Y)

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.UniformNearness
