import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussBaseField
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GaussBaseField in
theorem isGaussTuple_variables (Z : LaterGaussExtension Y) : IsGaussTuple (normValuation Ω) K.val (allVars Z) (Fin.cons Y.ru Z.r) := by
  have hA : IsGaussTuple (normValuation Ω) (adjoinParams K a).val ![Y.u] ![Y.ru] := isGaussTuple_of_append_left Y.gauss
  have hK : IsGaussTuple (normValuation Ω) K.val ![Y.u] ![Y.ru] := MonomialElements.isGaussTuple_of_le (le_adjoinParams K a) hA
  have hApp : IsGaussTuple (normValuation Ω) K.val (Fin.append ![Y.u] Z.b) (Fin.append ![Y.ru] Z.r) :=
    CompatibleFamilies.isGaussTuple_append hK (isGaussTuple_gaussVar_of_le_gaussBaseField Z (adjoinParams_le le_gaussBaseField vecCons_distinguishedVar_mem_gaussBaseField))
  exact isGaussTuple_cons_of_append hApp

end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
