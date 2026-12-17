import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ResidueTrdegBound
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PointsOverValuation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselianFunctionValuesInHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselianRestrictedPowerSeries
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussNormRestrictedSeries
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.LargeCompleteHahnField
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.FramedRing
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.EmbeddedLocalUniformizationDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamily
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ParameterFamilies
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace PushedEmbedding
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {L : IntermediateField k Ω}

theorem preservesCenterAndLowersCorank_pushedEmbedding [CompleteSpace Ω] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] (hB : IsLargeExtension k Ω) (hT : HenselianIsRestrictedPowerSeries.{u})
    (hG : GaussNormOfRestrictedSeries.{u}) (hL : HenselianFunctionValuesMemHenselization k Ω) (D : PushedEmbeddingData X L) (hK : IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) K)) : PreservesCenterAndLowersCorank D.Y := by
  have hw := isAdmissibleBase_of_isLargeExtension hB
  have hA := HenselianValuations.HenselizationAndKrasner.abhyankarInequality hw
  refine ⟨fun f hf => ?_, fun i f hf => ?_, ?_, ?_, isRankOneValuedFunctionField_embedding_fieldRange hB D hK⟩
  · let b : chartSubring X.C₃ := ⟨⟨f, mem_of_mem_ring X.C₃ hf⟩, hf⟩
    have hfb : f = IntermediateField.inclusion le_sup_left (b : K) := Subtype.ext rfl
    rw [hfb, D.pushedEmbedding_restrict_eq]
    obtain ⟨h1, h2⟩ := norm_baseEmbedding_sub_lt_one D b
    refine ⟨h2, fun hlt => ?_, h1⟩
    have e : D.Q₀ (b : K) = (D.Q₀ (b : K) - ((b : K) : Ω)) + ((b : K) : Ω) := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 hlt)
  · have hx : X.C₃.x i ∈ K := mem_of_mem_ring X.C₃ (X.C₃.x_mem i).1
    have hfb : f = IntermediateField.inclusion le_sup_left (⟨X.C₃.x i, hx⟩ : K) := Subtype.ext hf
    rw [hfb, D.pushedEmbedding_restrict_eq]
    exact norm_baseEmbedding_boundaryCoord D i hx
  · have hKfin : Algebra.trdeg k K < Cardinal.aleph0 := by
      have := hK.1
      exact trdeg_lt_aleph0 k K
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 hKfin
    have hQt : Algebra.trdeg k D.Y.Q.fieldRange = ((m + 1 : ℕ) : Cardinal) := by
      rw [trdeg_embedding_fieldRange_eq_add_one hB D hK, hm]
      push_cast
      rfl
    have hr1 := rationalRank_embedding_fieldRange_le_add_one hB hT hG hL D hK
    have hr2 := rationalRank_add_one_le_embedding_fieldRange hB D hK
    have hs := residueTrdeg_add_one_le hB hT hG hL D hK
    have hab := (hA D.Y.Q.fieldRange (essFiniteType_embedding_fieldRange D hK.1) hw).2.2
    rw [hQt, Nat.cast_le] at hab
    unfold corank
    rw [hQt, hm, Cardinal.toNat_natCast, Cardinal.toNat_natCast]
    omega
  · rw [(transcendental_gaussVariable_and_rationalRank_eq hB D hK).2]
    exact le_antisymm (rationalRank_embedding_fieldRange_le_add_one hB hT hG hL D hK) (rationalRank_add_one_le_embedding_fieldRange hB D hK)

theorem exists_pushedEmbedding_isGaussTuple [CompleteSpace Ω] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] (hB : IsLargeExtension k Ω) (hT : HenselianIsRestrictedPowerSeries.{u})
    (hG : GaussNormOfRestrictedSeries.{u}) (X : ChartTower p K a FF ℓA) (hK : IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) K)) (M : IntermediateField k Ω)
    (hM : Algebra.trdeg k M < Cardinal.aleph0) :
    ∃ Y : PushedEmbedding X, PreservesCenterAndLowersCorank Y ∧ MovesPointsOverValuation Y ∧
      IsGaussTuple (normValuation Ω) (M ⊔ adjoinParams K a).val (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) (Fin.append ![Y.ru] 1) := by
  have hL : HenselianFunctionValuesMemHenselization k Ω := henselianFunctionValuesMemHenselization_of_isGround hB.ground
  obtain ⟨D⟩ := nonempty_pushedEmbeddingData hB hT hG hL X hK M hM
  exact ⟨D.Y, preservesCenterAndLowersCorank_pushedEmbedding hB hT hG hL D hK, movesPointsOverValuation_pushedEmbedding hB hT hL D, D.hgauss⟩

end PushedEmbedding

theorem existsGaussPushPoint_of_henselian_of_gaussNorm (hHahnFieldIsLargeAndComplete : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HahnFieldIsLargeAndComplete.{u}) (hT : HenselianIsRestrictedPowerSeries.{u}) (hG : GaussNormOfRestrictedSeries.{u}) : ExistsGaussPushPoint.{u} := by
  intro kk _ _ gr κ _ _ _ _ p _ _ hrk hH K N a n FF nA ℓA X hK _ _ _ M hM
  obtain ⟨hBig, hC⟩ := hHahnFieldIsLargeAndComplete kk gr κ p hrk hH
  haveI : IsAlgClosed gr.Eb := hBig.ground.1
  have : IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ) := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.hahnField_isAlgClosed κ
  exact PushedEmbedding.exists_pushedEmbedding_isGaussTuple hBig hT hG X hK M hM

theorem existsGaussPushPoint_of_hahnFieldIsLargeAndComplete (hHahnFieldIsLargeAndComplete : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HahnFieldIsLargeAndComplete.{u}) : ExistsGaussPushPoint.{u} := existsGaussPushPoint_of_henselian_of_gaussNorm hHahnFieldIsLargeAndComplete henselianIsRestrictedPowerSeries gaussNormOfRestrictedSeries

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
