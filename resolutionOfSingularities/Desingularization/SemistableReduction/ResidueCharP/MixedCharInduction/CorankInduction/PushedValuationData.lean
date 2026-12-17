import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PushedEmbeddings
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilityProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.IsometricAlgEquivExtension
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.FramedRing
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.EmbeddedLocalUniformizationDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamily
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HahnEmbeddings.UniversalHahnDomain
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PushedFamily
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.BackwardStabilityDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PushedEmbeddingDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GradedClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Move
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Twist
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LeastMissingCoefficient
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace PushedFamily
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
section
variable {kk : Type u} [Field kk] {gr : Desingularization.SemistableReduction.LevelIdeals.RankOneBase kk} {κ : Type u} [Field κ] [TeichmullerSeries.Parameters κ] [Algebra kk κ] [Algebra gr.Eb (OfResidueField κ)]
variable {p : ℕ} {K₀ : IntermediateField gr.Eb (OfResidueField κ)} {j : ℕ} {T : Fin j → OfResidueField κ} {N n nA : ℕ}
  {a : Fin N → OfResidueField κ} {FF : Fin n → ParameterFamily (adjoinParams K₀ T) a}
  {ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) (adjoinParams K₀ T)) (OfResidueField κ) 1} {X : ChartTower p (adjoinParams K₀ T) a FF ℓA}

theorem exists_pushedValuationData_of_isPushedFamily (Y : PushedEmbedding X) (hY : PreservesCenterAndLowersCorank Y) (hg : IsGaussTuple (normValuation _) Y.Q.fieldRange.val (Fin.append a Y.c) 1)
    (hF : ∀ t, ∃ Φ₁, IsPushedFamily Y t Φ₁) (hTh : ∃ Θp, IsThetaPlus Y Θp) (hτ : ∃ τ, IsTorusOfParameter Y τ)
    (hfull : IsFull (normValuation _) Y.Q.fieldRange) :
    ∃ Z : PushedValuationData X, Z.u = Y.u ∧ Z.ru = Y.ru ∧ Z.s' = Y.s' ∧ Z.c = Y.c := by
  choose F hF using hF
  obtain ⟨Θp, hΘ⟩ := hTh
  obtain ⟨τ, hτ⟩ := hτ
  refine ⟨{
    u := Y.u
    ru := Y.ru
    s' := Y.s'
    c := Y.c
    ru_pos := Y.ru_pos
    ru_lt := Y.ru_lt
    ru_gt := Y.ru_gt
    indep := Y.indep
    gauss := Y.gauss
    Q := Y.Q
    Q_u := Y.Q_u
    Q_eq := Y.Q_eq
    FF₁ := F
    Θp := Θp
    τ := τ
    gauss₁ := hg
    pushedFamily_apply_pushedVar := ⟨fun t => (hF t).1, hΘ.1⟩
    ind := fun S hS π hπ hQ ha t f hf f' => (hF t).2.1 S hS π hπ hQ ha f hf f'
    ind' := fun Qa h1 h2 t f h hf hh => (hF t).2.2.1 Qa h1 h2 f h hf hh
    Θp_eq := hΘ.2.1
    τ_eq := hτ.1
    grp := ⟨fun t => (hF t).2.2.2, hΘ.2.2, hτ.2⟩
    full := hfull
    cor_lt := hY.2.2.1
    rank_eq := hY.2.2.2.1 }, rfl, rfl, rfl, rfl⟩

end
end PushedFamily
end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
