import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.CharacteristicSplitting
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.ResolutionImpliesGroundChart
import Desingularization.SemistableReduction.ResidueCharP.SemistableReductionOfResidueChar
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

theorem localUniformizationAtFiniteTypeSubfields_of_monomial {kk : Type u} [Field kk] (g : RankOneBase kk) (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] [Algebra g.Eb Ω]
    (hO : IsAmbientFieldOfGround g Ω) (hE : Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.ChartDescent.HasMonomialLocalUniformizationOnSubfields g.Eb Ω (normValuation Ω)) : LocalUniformizationAtFiniteTypeSubfields g Ω := by
  intro K₀ hK Q
  refine hE Q.fieldRange (isValuedFunctionField_restrict_of_isAmbientField g Ω hO _ ?_)
  exact (Algebra.EssFiniteType.iff_of_algEquiv (AlgEquiv.ofInjectiveField Q)).1 hK

theorem hasChartsAfterGaussExtensionOfHypotheses_of_isAmbientFieldOfGround {kk : Type u} [Field kk] (g : RankOneBase kk) (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] [Algebra g.Eb Ω] (p : ℕ) [Fact p.Prime]
    [CharP kk p] (hEL : Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.ChartDescent.HasMonomialLocalUniformizationOnSubfields g.Eb Ω (normValuation Ω)) (hO : IsAmbientFieldOfGround g Ω) (hEm : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.EmbedsValuedFunctionFields g.vE Ω) (hb : CorankInductionBase g.Eb Ω) (hs : CorankInductionStep g.Eb Ω)
    (hLev : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsFieldOfDefinition g.vE) (hDiv : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial g.Eb Ω (normValuation Ω)) : HasChartsAfterGaussExtensionOfHypotheses g.vE :=
  groundChartTheoremFromAmbient_of_divisors g Ω p hLev hDiv hO hEm (existsChartStableWithDistinguishedCoordinate_of_chartTheorem g.vE Ω (chartTheorem_of_corankInduction g Ω p hO hDiv (corankInduction_of_base_of_step hb hs))) (localUniformizationAtFiniteTypeSubfields_of_monomial g Ω hO hEL)

theorem resolutionImpliesGroundChart_of_mixedChar_of_equalChar (hM : MixedCharResolutionImpliesGroundChartTheorem.{u}) (hE : EqualCharResolutionImpliesGroundChartTheorem.{u}) : ResidueCharResolutionImpliesGroundChartTheorem.{u} := by
  intro hR p _ kk _ _ _ g
  obtain ⟨hRM, hRE⟩ := residueChar_iff_mixedChar_and_posChar.1 hR
  rcases g.charZero_or_charP p with h | h
  · exact hM hRM p kk g
  · exact hE hRE p kk g

end Desingularization.SemistableReduction.LevelIdeals
