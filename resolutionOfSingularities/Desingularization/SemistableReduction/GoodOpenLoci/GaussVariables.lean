import Desingularization.SemistableReduction.StableCharts.GaussBaseField
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

open Desingularization.SemistableReduction.FormalFlows.TowerExtensions.GaussBaseField in
theorem isGaussTuple_variables (Z : LaterGaussExtension Y) : IsGaussTuple (normValuation Ω) K.val (parameterAndGaussVariables Z) (Fin.cons Y.ru Z.r) := by
  have hu_a : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val ![Y.u] ![Y.ru] := isGaussTuple_of_append_left Y.gauss
  have hu_K : IsGaussTuple (normValuation Ω) K.val ![Y.u] ![Y.ru] := MonomialElements.isGaussTuple_of_le (le_adjoinTuple K a) hu_a
  have c7 : IsGaussTuple (normValuation Ω) K.val (Fin.append ![Y.u] Z.b) (Fin.append ![Y.ru] Z.r) :=
    ProductChartPushforward.isGaussTuple_append hu_K (isGaussTuple_gaussVariables_of_le_gaussBaseField Z (adjoinTuple_le base_le_gaussBaseField vecCons_parameter_mem_gaussBaseField))
  exact isGaussTuple_cons_of_append c7

end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
