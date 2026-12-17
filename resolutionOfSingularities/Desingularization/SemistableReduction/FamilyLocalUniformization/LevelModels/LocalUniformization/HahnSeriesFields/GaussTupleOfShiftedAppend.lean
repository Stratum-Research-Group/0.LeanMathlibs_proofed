import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.EmbeddingToChartRing
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.Specialization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleOfNear
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.ValueRing
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.CommonDenominator
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters
namespace ChartExtension
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

theorem isGaussTuple_left_of_append_shiftVar (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (hG : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b).val (Fin.append a Y.c) 1) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b).val a 1 := by
  have h := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.isGaussTuple_comp_of_injective hG (Fin.castAdd_injective N X.e)
  have e1 : (Fin.append a Y.c ∘ Fin.castAdd X.e) = a := by
    funext i
    simp
  have e2 : ((1 : Fin (N + X.e) → ℝ≥0) ∘ Fin.castAdd X.e) = 1 := by
    funext i
    simp
  rw [e1, e2] at h
  exact h

theorem isGaussTuple_append_letterVar_of_append_shiftVar (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (hG : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b).val (Fin.append a Y.c) 1) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b).val (Fin.append a Y.s') 1 := by
  have ha := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ChartExtension.isGaussTuple_left_of_append_shiftVar Z hG
  have hK : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K.val a 1 :=
    Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.isGaussTuple_of_le ((le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]).trans le_sup_left) ha
  have hF := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.gaussTuplesOfGaussBase (X := X) (Y := Y) Z hK
  have hle : (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b ⊔ IntermediateField.adjoin k (Set.range a)) ≤
      Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) ![Y.u]) Z.b := by
    refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
    · exact le_sup_left.trans (le_sup_left.trans le_sup_left)
    · exact le_sup_right.trans le_sup_left
    · exact le_sup_right
    · exact le_sup_right.trans (le_sup_left.trans le_sup_left)
  have hs := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.isGaussTuple_of_le hle hF.2.2.2.1
  have h := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.isGaussTuple_append hF.1 hs
  have e : (Fin.append (1 : Fin N → ℝ≥0) (1 : Fin X.e → ℝ≥0)) = 1 := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  rw [e] at h
  exact h

end
end ChartExtension
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords
