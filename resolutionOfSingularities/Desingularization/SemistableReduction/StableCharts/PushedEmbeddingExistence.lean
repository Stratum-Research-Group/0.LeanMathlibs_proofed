import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.ResidueTranscendenceDegree
import Desingularization.SemistableReduction.StableCharts.PushedEmbeddingMovesWithPoint
import Desingularization.SemistableReduction.StableCharts.HenselianValuesInHenselization
import Desingularization.SemistableReduction.StableCharts.HenselianRestrictedPowerSeries
import Desingularization.SemistableReduction.StableCharts.RestrictedPowerSeriesGaussNorm
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace PushedEmbedding
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {L : IntermediateField k Ω}

theorem pushedEmbeddingSpec_point [CompleteSpace Ω] [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hB : LargeField k Ω) (hT : HenselianFunctionsAreRestrictedPowerSeries.{u})
    (hG : RestrictedPowerSeriesGaussNorm.{u}) (hL : HenselianValuesMemHenselization k Ω) (D : PushedEmbeddingData X L) (hK : Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation Ω) K)) : PushedEmbeddingSpec D.Y := by
  have hw := isTrivialOnBase_of_largeField hB
  have hA := ImmediateExtensions.HenselizationPropositions.abhyankarInequality hw
  refine ⟨fun f hf => ?_, fun i f hf => ?_, ?_, ?_, isRankOneFunctionFieldValuation_fieldRange_embedding hB D hK⟩
  · let b : chartSubring X.C₃ := ⟨⟨f, mem_of_mem_localRing X.C₃ hf⟩, hf⟩
    have hfb : f = IntermediateField.inclusion le_sup_left (b : K) := Subtype.ext rfl
    rw [hfb, D.point_comp_inclusion]
    obtain ⟨h1, h2⟩ := norm_baseEmbedding_sub_lt_one_and_le_one D b
    refine ⟨h2, fun hlt => ?_, h1⟩
    have e : D.Q₀ (b : K) = (D.Q₀ (b : K) - ((b : K) : Ω)) + ((b : K) : Ω) := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 hlt)
  · have hx : X.C₃.x i ∈ K := mem_of_mem_localRing X.C₃ (X.C₃.x_mem i).1
    have hfb : f = IntermediateField.inclusion le_sup_left (⟨X.C₃.x i, hx⟩ : K) := Subtype.ext hf
    rw [hfb, D.point_comp_inclusion]
    exact norm_baseEmbedding_monomialCoordinates D i hx
  · have hKfin : Algebra.trdeg k K < Cardinal.aleph0 := by
      have := hK.1; exact trdeg_lt_aleph0 k K
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 hKfin
    have hQt : Algebra.trdeg k D.Y.Q.fieldRange = ((m + 1 : ℕ) : Cardinal) := by
      rw [trdeg_fieldRange_embedding hB D hK, hm]; push_cast; rfl
    have hr1 := rationalRank_fieldRange_embedding_le_add_one hB hT hG hL D hK
    have hr2 := add_one_le_rationalRank_fieldRange_embedding hB D hK
    have hs := residueTrdeg_add_one_le_fieldRange hB hT hG hL D hK
    have hab := (hA D.Y.Q.fieldRange (essFiniteType_fieldRange_embedding D hK.1) hw).2.2
    rw [hQt, Nat.cast_le] at hab
    unfold corank
    rw [hQt, hm, Cardinal.toNat_natCast, Cardinal.toNat_natCast]
    omega
  · rw [(transcendental_parameter_and_rationalRank_adjoinTuple hB D hK).2]
    exact le_antisymm (rationalRank_fieldRange_embedding_le_add_one hB hT hG hL D hK) (add_one_le_rationalRank_fieldRange_embedding hB D hK)

theorem exists_pushedEmbedding_isGaussTuple [CompleteSpace Ω] [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hB : LargeField k Ω) (hT : HenselianFunctionsAreRestrictedPowerSeries.{u})
    (hG : RestrictedPowerSeriesGaussNorm.{u}) (X : ChartTowerData p K a FF ℓA) (hK : Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation Ω) K)) (M : IntermediateField k Ω)
    (hM : Algebra.trdeg k M < Cardinal.aleph0) :
    ∃ Y : PushedEmbedding X, PushedEmbeddingSpec Y ∧ PushedEmbeddingMovesWithPoint Y ∧
      IsGaussTuple (normValuation Ω) (M ⊔ adjoinTuple K a).val (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) (Fin.append ![Y.ru] 1) := by
  have hL : HenselianValuesMemHenselization k Ω := henselianValuesMemHenselization_of_isAlgClosed (isTrivialOnBase_of_largeField hB)
  obtain ⟨D⟩ := nonempty_pushedEmbeddingData hB hT hG hL X hK M hM
  exact ⟨D.Y, pushedEmbeddingSpec_point hB hT hG hL D hK, pushedEmbeddingMovesWithPoint hB hT hL D, D.hgauss⟩

end PushedEmbedding

theorem existsPushedEmbedding_of_restrictedPowerSeries (hT : HenselianFunctionsAreRestrictedPowerSeries.{u}) (hG : RestrictedPowerSeriesGaussNorm.{u}) : ExistsPushedEmbedding.{u} := by
  intro k κ _ _ _ _ _ p _ _ hinf K N a n FF nA ℓA X hK _ _ _ M hM
  have hBig := (Desingularization.SemistableReduction.EquivariantActions.largeAndComplete k κ p hinf).1
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  exact PushedEmbedding.exists_pushedEmbedding_isGaussTuple hBig hT hG X hK M hM

theorem existsPushedEmbedding : ExistsPushedEmbedding.{u} := existsPushedEmbedding_of_restrictedPowerSeries henselianFunctionsAreRestrictedPowerSeries restrictedPowerSeriesGaussNorm

end Desingularization.SemistableReduction.FormalFlows
