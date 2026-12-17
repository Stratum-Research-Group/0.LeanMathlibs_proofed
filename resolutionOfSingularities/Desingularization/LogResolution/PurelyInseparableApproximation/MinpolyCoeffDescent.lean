import Desingularization.LogResolution.PurelyInseparableApproximation.MinpolyOrbitFactorization
import Desingularization.LogResolution.PurelyInseparableApproximation.MapCoeffsLinear
open Polynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation

universe u
namespace Desingularization.LogResolution.DeckTransformations

theorem minpolyCoeffMemTateDescent_of_isometryExtends {p : ℕ} [Fact p.Prime] (hU : FiberSystems.IsometryExtends.{u}) (hR : ExistsNormOneRetraction.{u}) :
    MinpolyCoeffMemTateDescent.{u} p := by
  intro H _ _ _ _ P K' Kc Pc m w y hmaxi hK'P hsph hcard1 hcard2 hG hKc hy hPc hf1 i
  have hyi : IsIntegral Kc y := hy.isIntegral
  have hle := closure_adjoinVariables_le hK'P hKc hPc
  choose fc hfc1 hfc2 hfc3 using fun i => exists_isRestricted_of_memTateAlgebra (hf1 i)
  have hfc : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (fc i) ∧ (∀ I, ‖MvPowerSeries.coeff I (fc i)‖ ≤ 1) ∧
      (((minpoly Pc y).coeff i : Pc) : H) = Desingularization.NonarchimedeanAnalysis.evalTsum w (MvPowerSeries.map P.subtype (fc i)) :=
    fun i => ⟨hfc1 i, hfc2 i, (hfc3 i).symm⟩
  have hT := minpolyMap_coeff_mem_integralTateSubring (p := p) hU hmaxi hK'P hsph hcard1 hcard2 hG hKc hPc hle y hyi fc hfc i
  have e : (((minpolyMap hle y).coeff i : Pc) : H) = (((minpoly Kc y).coeff i : Kc) : H) := by
    unfold minpolyMap; rw [coeff_map]; rfl
  rw [e] at hT
  exact memTateAlgebra_of_mem_closure_adjoinVariables hR P K' Kc m w hK'P hsph hG hKc _ ((minpoly Kc y).coeff i).2 hT

end Desingularization.LogResolution.DeckTransformations
