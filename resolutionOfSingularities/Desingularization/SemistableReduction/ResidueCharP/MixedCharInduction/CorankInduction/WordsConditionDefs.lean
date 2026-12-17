import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AdjoinedLetters
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.TowerOverFieldDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
open IntermediateField
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.TowerData
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart hiding AllWordsSatisfyRelations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

variable (k Ω)
def WordsCondition : Prop := ∀ (p : ℕ) [Fact p.Prime] (hp1 : normValuation Ω (p : Ω) < 1) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω],
  IsLargeExtension k Ω → ∀ (K : IntermediateField k Ω), IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) K) → ∀ (N : ℕ) (a : Fin N → Ω),
  IsGaussTuple (normValuation Ω) K.val a 1 → ∀ (n : ℕ) (FF : Fin n → ParameterFamily K a) (nA : ℕ) (ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1),
  (∀ l, ∃ t j, IsLetterOfFamily (FF t) j (ℓA l)) → ∀ (e : ℕ) (Θ Θi : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e)
  (TH : ThetaPushProperties k Ω p K a FF Θ Θi) (Lt : AdjoinedLetters K a FF ℓA Θ Θi), WordsSatisfyRelations TH Lt

end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.TowerData
