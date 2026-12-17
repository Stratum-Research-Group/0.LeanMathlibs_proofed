import Desingularization.SemistableReduction.OrthonormalFrames.OrbitProductCoefficients
import Desingularization.SemistableReduction.OrthonormalFrames.TateAlgebraCoefficientMap
open Polynomial Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AffinoidFrames.PerfectClosureApproximation

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames

theorem minpolyMemTateOfMaximal_of_isometryExtends {p : ℕ} [Fact p.Prime] (hU : UniversalPolydiscs.IsometryExtends.{u}) (hR : ExistsNormOneRetraction.{u}) :
    MinpolyMemTateOfMaximal.{u} p := by
  intro H _ _ _ _ P K' Kc Pc m w y hmaxi hK'P hsph hcard1 hcard2 hG hKc hy hPc hf1 i
  have hyi : IsIntegral Kc y := hy.isIntegral
  have hle := closure_adjoinSubfield_le hK'P hKc hPc
  choose fc hfc1 hfc2 hfc3 using fun i => exists_isRestr_evalAt_eq_of_memTateAlgebra (hf1 i)
  have hfc : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (fc i) ∧ (∀ I, ‖MvPowerSeries.coeff I (fc i)‖ ≤ 1) ∧
      (((minpoly Pc y).coeff i : Pc) : H) = Desingularization.NonarchimedeanAnalysis.evalTsum w (MvPowerSeries.map P.subtype (fc i)) :=
    fun i => ⟨hfc1 i, hfc2 i, (hfc3 i).symm⟩
  have hT := minpolyMap_coeff_mem_tateIntegralSubring (p := p) hU hmaxi hK'P hsph hcard1 hcard2 hG hKc hPc hle y hyi fc hfc i
  have e : (((minpolyMap hle y).coeff i : Pc) : H) = (((minpoly Kc y).coeff i : Kc) : H) := by
    unfold minpolyMap; rw [coeff_map]; rfl
  rw [e] at hT
  exact memTateAlgebra_of_mem_closure_adjoinSubfield hR P K' Kc m w hK'P hsph hG hKc _ ((minpoly Kc y).coeff i).2 hT

end Desingularization.SemistableReduction.AffinoidFrames
