import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableChartTheorem.FrameTheorem
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.AmbientExtensionProperty
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.EmbeddedLocalUniformization
import Desingularization.SemistableReduction.LevelModels.HahnEmbedding.AmbientHahnField
import Desingularization.SemistableReduction.LevelModels.HahnEmbedding.ValuationEmbedding
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableChartTheorem.FieldOfDefinition
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

theorem stableChartTheoremHahnReformulated : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.StableChartTheoremHahnReformulated.{u} := by
  intro hT kk _ _ g κ _ _ _ _ p _ _ hrk hH _ K₀ j T hE hAI hLocalUniformization hFull N a hN ha n FF hgrp htor m Ax γ hγ A hA Ψ hΨ
  obtain ⟨s, u, c, ℓ, C, FF', Tor, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    hT kk g κ p hrk hH K₀ j T hE hAI hLocalUniformization hFull N a hN ha n (fun t => Desingularization.SemistableReduction.LevelSubrings.DefinitionEquivalences.ofEquivFamily (FF t)) hgrp htor m Ax γ hγ A hA Ψ hΨ
  exact ⟨s, u, c, ℓ, C, fun t => Desingularization.SemistableReduction.LevelSubrings.DefinitionEquivalences.toEquivFamily (FF' t), fun i => Desingularization.SemistableReduction.LevelSubrings.DefinitionEquivalences.toEquivFamily (Tor i), h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem existsIsometricEmbeddingHahn : Desingularization.SemistableReduction.LevelSubrings.ExistsIsometricEmbeddingHahn.{u} := by
  intro kk _ _ g κ _ _ _ _ p _ _ hrk hH K _ _ htr v hv
  exact Desingularization.SemistableReduction.LevelSubrings.HahnEmbedding.exists_valuation_embedding_of_isHahnEmbedding g κ p hrk hH K htr v hv

theorem extensionPropertyAtEssFiniteType_of_posChar (hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω]
    [Algebra g.Eb Ω] (p : ℕ) (hp : p.Prime) (hc : CharP Ω p) (hO : Desingularization.SemistableReduction.LevelSubrings.IsAmbientField g Ω) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExtensionPropertyAtEssFiniteType g Ω := fun K₀ hK =>
  Desingularization.SemistableReduction.LevelSubrings.imagesExtensionPropertyOfAmbient kk g Ω hO (Desingularization.SemistableReduction.LevelSubrings.embeddedLocalUniformizationOfResolution hR p hp g.Eb Ω (Desingularization.SemistableReduction.LevelSubrings.normValuation Ω) hc hO.algc hO.cpl) K₀ hK

theorem frameTheoremOfAlgebraicInputs_of_isometricEmbedding (hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) (hBig : Desingularization.SemistableReduction.LevelSubrings.HahnFieldIsAmbient.{u}) (hE : Desingularization.SemistableReduction.LevelSubrings.ExistsIsometricEmbeddingHahn.{u}) (hT : Desingularization.SemistableReduction.LevelSubrings.StableChartTheoremHahn.{u}) (hA : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.StableChartTheoremHahnReformulated.{u}) (hB : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FrameTheoremOfHahnFieldInputs.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FrameTheoremOfAlgebraicInputs.{u} := by
  intro p _ kk _ _ _ g rft hGR hGaussExtensionProperties hRS hAW hVariableTorusIsFamily hStandardFacts
  obtain ⟨κ, _, _, _, _, hrk, hH⟩ := Desingularization.SemistableReduction.LevelSubrings.HahnEmbedding.exists_isHahnEmbedding_of_charP g p
  have hO : Desingularization.SemistableReduction.LevelSubrings.IsAmbientField g (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) := hBig kk g κ p hrk hH
  have : CharP g.Eb p := charP_of_injective_algebraMap (algebraMap kk g.Eb).injective p
  have hc : CharP (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) p := charP_of_injective_algebraMap (algebraMap g.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)).injective p
  have hEm : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.EmbedsValuedFunctionFields g.vE (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) := hE kk g κ p hrk hH
  have hTA : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsChartStableWithDistinguishedCoordinate g.vE (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) := hA hT kk g κ p hrk hH
  have hEL : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExtensionPropertyAtEssFiniteType g (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extensionPropertyAtEssFiniteType_of_posChar hR g (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) p Fact.out hc hO
  exact hB kk g κ p hrk hH hO hEm hTA hEL rft hGR hGaussExtensionProperties hRS hAW hVariableTorusIsFamily hStandardFacts

theorem frameTheoremOfAlgebraicInputs_of_stableChartTheoremHahn (hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) (hT : Desingularization.SemistableReduction.LevelSubrings.StableChartTheoremHahn.{u}) (hB : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FrameTheoremOfHahnFieldInputs.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FrameTheoremOfAlgebraicInputs.{u} :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.frameTheoremOfAlgebraicInputs_of_isometricEmbedding hR Desingularization.SemistableReduction.LevelSubrings.HahnEmbedding.hahnFieldIsAmbient Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsIsometricEmbeddingHahn hT Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stableChartTheoremHahnReformulated hB

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
