import Desingularization.LogResolution.StableChartRefinement.GaussBaseField
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

open Desingularization.LogResolution.PushedBall.ChartDynamics.GaussBaseField in
theorem isGaussTuple_variables (Z : GaussExtension Y) : IsGaussTuple (normValuation Ω) K.val (allGaussVars Z) (Fin.cons Y.ru Z.r) := by
  have hu_a : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val ![Y.u] ![Y.ru] := isGaussTuple_of_append_left Y.gauss
  have hu_K : IsGaussTuple (normValuation Ω) K.val ![Y.u] ![Y.ru] := MonomialElements.isGaussTuple_of_le (le_adjoinTuple K a) hu_a
  have hb : IsGaussTuple (normValuation Ω) K.val (Fin.append ![Y.u] Z.b) (Fin.append ![Y.ru] Z.r) :=
    PushedFamilies.isGaussTuple_append hu_K (isGaussTuple_gaussVars_of_le_gaussBaseField Z (adjoinTuple_le le_gaussBaseField singleton_gaussVariable_mem_gaussBaseField))
  exact isGaussTuple_cons_of_append hb

end ChartDynamics
end Desingularization.LogResolution.PushedBall
