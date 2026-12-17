import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TowerFromData
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.TowerOverFieldDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.WordsConditionDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.TowerDataDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.AdmissibleBaseHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.HenselizationImmediate
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantSeparable
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantHenselization
open MvPolynomial
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.TowerData
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases hiding ExistsPushTowerOverChart
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart hiding ExistsTowerData existsPushTowerOverChart_of_henselization_of_denseValue
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExtensionTransfer
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

theorem existsTowerOverField_of_thetaActionCompatible {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (hM : ThetaActionCompatible.{u}) (hT : ExistsTowerData.{u}) (hDiv : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial k Ω (normValuation Ω)) (hMemLocalHenselization : MemLocalHenselizationEventually k Ω) (hDV : DenseValueGroupOfPositiveCorank k Ω) :
    ExistsTowerOverField k Ω := by
  intro p _ hp1 _ _ _ hB K hV hE hF hPC N a hG n FF nA ℓA hLet e Θ Θi hTH A hA S₁ hS₁ θ₀ hθ₀
  obtain ⟨TH⟩ := hTH
  obtain ⟨S⟩ := nonempty_setup hV hE hG
  obtain ⟨Lt⟩ := nonempty_adjoinedLetters hB hV.1 hG FF ℓA hLet TH.e_pos Θ Θi TH.gr
  obtain ⟨D, hDen, hSees, hθ1, hθ2⟩ :=
    hT p hp1 hB hDiv hMemLocalHenselization hDV K hV hE hF hPC N a hG n FF nA ℓA hLet e Θ Θi TH Lt S A hA S₁ hS₁ θ₀ hθ₀
  have hq : 0 < p ^ TH.D := pow_pos (Fact.out : p.Prime).pos _
  exact ⟨D.baseChart, towerOfData hM hq D, hDen, hSees, hθ1, hθ2⟩

end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.TowerData
