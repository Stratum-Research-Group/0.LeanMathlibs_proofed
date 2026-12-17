import Desingularization.WeakFactorization.CharacterFamily.RationalExponentPeriodicity
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.ToricTowers

universe u

namespace Desingularization.WeakFactorization.TorusChart

open Desingularization.WeakFactorization.WeightedMonomials Desingularization.WeakFactorization.CharacterFamily

theorem chart_ideal_of_first_blowup (k : Type u) [Field k] [PerfectField k] : Desingularization.WeakFactorization.ToricTowers.CoefficientIdealOfToric k := by
  intro K _ _ X N sg R D T hOK hN hsg
  obtain ⟨χ, hχ⟩ := hOK.1
  let cf : CoefficientFamily T :=
    { coefficient := shiftedCharacter T χ
      weight := weight_shiftedCharacter T χ hχ
      marked := marked_shiftedCharacter T χ
      order := fun l i => rationalExponent_nonneg T hN χ hχ l i
      periodic := fun l i => rationalExponent_periodic T hN χ hχ l i }
  refine ⟨cf, fun l i => rationalExponent_lt_one T hN χ hχ l i, fun S w => ?_⟩
  exact graded_ideal_eq_chart_ideal (shiftedCharacter T χ) S w (fun v => twist_ideal_eq_span_monomial T hOK hN hsg χ hχ v)
    (fun m hm => monomial_generator_mem T hOK hN χ hχ w m hm)

end Desingularization.WeakFactorization.TorusChart
