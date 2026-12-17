import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ValuationChartFiniteness
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.UniformlyCloseInHahnField
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem isGaussTuple_append_shiftVar [CompleteSpace Ω] (Y : PushedEmbedding X) (hga : IsGaussTuple (normValuation Ω) K.val a 1) (d : Fin X.e → Ω)
    (hd : IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange).val d 1) :
    IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val (Fin.append Y.c d) 1 := by
  have h1 := isGaussTuple_comp_of_injective (isGaussTuple_fieldRange_embedding henselianIsRestrictedPowerSeries Y hga) (Fin.natAdd_injective X.e N)
  have hc : IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val Y.c 1 := by
    convert h1 using 1 <;> funext i <;> simp
  have hle : Y.Q.fieldRange ⊔ adjoin k (range Y.c) ≤
      adjoinParams (adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange := by
    refine sup_le le_sup_right (le_trans ?_ le_sup_left)
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have := PushedEmbedding.mem_adjoinParams (adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) (Fin.natAdd 1 (Fin.natAdd X.e i))
    rwa [Fin.append_right, Fin.append_right] at this
  have h2 := isGaussTuple_append hc (isGaussTuple_of_le hle hd)
  rwa [EventuallyOnCharts.append_one_one] at h2

end
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.UniformlyCloseInHahnField
