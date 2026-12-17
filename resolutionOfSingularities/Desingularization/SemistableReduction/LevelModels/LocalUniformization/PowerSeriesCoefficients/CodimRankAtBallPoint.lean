import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BallPointConditions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CodimensionBlowupConditions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CodimensionMonotonicity
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem codimRankAtBallPoint_of_codimLEStableUnderBlowup (hM : CommutativeAlgebra.ModelProperties vk) (hCodimLEStableUnderBlowup : CodimLEStableUnderBlowup vk) (hctr : CodimLEImpliesRankCondition vk) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.BallCodimRankConditions.CodimRankAtBallPoint vk := by
  intro A B i T N s V C c J' m hset hcod y hy
  have hyW : y ∈ normalizedBlowup A.variety s := hset.op.1 hy
  have hQ : A.F.IsAdmissibleIdeal A.F.X s := hset.st.1
  have hmod : A.F.IsAdmissibleBlowup (normalizedBlowup A.F.X s) := ⟨s, hQ, rfl⟩
  obtain ⟨w, hw, -, hwc⟩ := (hM.surj hmod hyW).1
  have hself : A.F.IsAdmissibleBlowup A.F.X := (hM.self A.F).1
  have hop : IsOpenSubspace A.F.X A.F.X := AgreementModNonunits.isOpenSubspace_self A.F.var
  have h1 : A.c.CodimLE A.F.X w (m + 1) := hcod w hw
  have h2 : A.c.CodimLE (normalizedBlowup A.F.X s) w (m + 1) :=
    hCodimLEStableUnderBlowup A.K A.j A.F A.F.X A.F.X A.c hself hop A.F.inv w hw s (m + 1) hset.st h1
  exact hctr A.K A.j A.F A.F.X A.F.X A.c (normalizedBlowup A.F.X s) hself hop A.F.inv
    (Or.inr ⟨s, ⟨hQ.1, hQ.2.1, hset.st.2⟩, hQ.2.2, rfl⟩) w hw y hyW hwc (m + 1) h2

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
