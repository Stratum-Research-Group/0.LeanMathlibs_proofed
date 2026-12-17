import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CodimensionRankConditions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

namespace OpenSubspace
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem isOpenSubspace_self {K : Type u} [Field K] [Algebra k K] {j : ℕ} (F : EquivariantVarietyWithBoundary vk K j) : IsOpenSubspace F.X F.X :=
  ⟨subset_rfl, fun R hR => by
    obtain ⟨A, hA, _, hRA, hAX⟩ := F.inv R hR
    exact ⟨A, hA, hRA, hAX⟩⟩

end OpenSubspace

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem codimAll_of_codimToRank_of_rankToCodim (hModel : CommutativeAlgebra.ModelProperties vk) (hCR : CodimLEImpliesRankCondition vk) (hRC : RankConditionImpliesCodimLE vk) : CodimLEIffRankAtAllPoints vk := by
  intro A m
  have hM : A.F.IsAdmissibleBlowup A.F.X := (hModel.self A.F).1
  have hO : IsOpenSubspace A.F.X A.F.X := OpenSubspace.isOpenSubspace_self A.F
  constructor
  · intro hcod z hz
    obtain ⟨⟨w, hw, -, hwz⟩, -⟩ := hModel.surj hM hz
    exact hCR A.K A.j A.F A.F.X A.F.X A.c A.F.X hM hO A.F.inv (Or.inl rfl) w hw z hz hwz m (hcod w hw)
  · intro hall w hw
    obtain ⟨z, hz, hwz⟩ := hw.2.2
    exact hRC A.K A.j A.F A.F.X A.F.X A.c A.F.X hM hO A.F.inv (Or.inl rfl) w hw z hz hwz m (hall z hz)

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
