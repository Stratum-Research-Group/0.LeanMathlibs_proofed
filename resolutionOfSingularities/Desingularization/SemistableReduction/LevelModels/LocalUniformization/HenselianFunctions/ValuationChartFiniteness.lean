import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ThetaAdditiveNear
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ThetaPushHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleIsometry
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleAppend
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussVariableShiftParams
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TranscendenceDegree
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TowerLevels
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.IsometricShift
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FieldRangeRestrict
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.UniformlyCloseInHahnField
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem fg_of_valuationChart (C : ValuationChart (normValuation Ω) K) : K.FG := by
  obtain ⟨B, ⟨⟨s, hs⟩, -, hK⟩, -⟩ := C.aff
  refine ⟨s, le_antisymm ?_ ?_⟩
  · rw [IntermediateField.adjoin_le_iff]
    intro x hx
    have hxB : x ∈ B := hs ▸ Algebra.subset_adjoin hx
    exact (hK x).2 ⟨x, hxB, 1, B.one_mem, (div_one x).symm⟩
  · intro f hf
    obtain ⟨g, hg, h, hh, rfl⟩ := (hK f).1 hf
    rw [← hs] at hg hh
    have hle : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (s : Set Ω) ≤ (IntermediateField.adjoin k (s : Set Ω)).toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) :=
      Algebra.adjoin_le (IntermediateField.subset_adjoin k _)
    exact div_mem (hle hg) (hle hh)

theorem trdeg_adjoin_sup_fieldRange_finite (Y : PushedEmbedding X) :
    Algebra.trdeg k ↥(adjoinParams (adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange :
      IntermediateField k Ω) < Cardinal.aleph0 := by
  have hL : Algebra.trdeg k Y.Q.fieldRange < Cardinal.aleph0 := by
    rw [JacobianBound.trdeg_fieldRange]; exact CastChart.trdeg_adjoinParams_lt_of_trdeg_lt (PushedEmbedding.trdeg_finite X) _
  have hG : (adjoinParams (adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c))).FG :=
    fg_sup (fg_sup (fg_of_valuationChart X.C₁) (fg_adjoin_of_finite (finite_range a)))
      (fg_adjoin_of_finite (finite_range _))
  rw [sup_comm]
  exact PushedEmbedding.trdeg_sup_finite_of_fg _ _ hL hG

end
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.UniformlyCloseInHahnField
