import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.CorankDecrease
import Desingularization.LogResolution.StableChartRefinement.FullFieldRange
import Desingularization.LogResolution.StableChartRefinement.PushedPointTransport
import Desingularization.LogResolution.StableChartRefinement.HenselizationInProductCharts
import Desingularization.LogResolution.StableChartRefinement.NormLtOneIdeal
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionTateExpansion
import Desingularization.LogResolution.StableChartRefinement.RestrictedPowerSeriesGaussNorm
open IntermediateField MvPolynomial Set
open scoped NNReal

universe u

namespace Desingularization.LogResolution.PushedBall

open Desingularization.LogResolution.LocalMonomialization

namespace PushedPoint

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {L : IntermediateField k Ω}

theorem pushedHasSmallerCorank_point [CompleteSpace Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω] (hB : IsLargeHahnField k Ω) (hT : PresentedFunctionTateExpansion.{u})
    (hG : RestrictedPowerSeriesGaussNorm.{u}) (hL : HenselianFunctionValuesMemHenselization k Ω) (D : PushedPointData X L) (hK : IsValuedFunctionFieldOverGround κg K)
    (hE : HasLocalMonomialization κg (normValuation Ω) K) : PushedHasSmallerCorank D.Y := by
  refine ⟨fun f hf => ?_, fun i f hf => ?_, corank_fieldRange_lt hB hT hG hL D hK, ?_, isValuedFunctionFieldOverGround_embedding_fieldRange D hK, ?_,
    isFull_fieldRange_embedding (isTrivialOn_normValuation_of_isLargeHahnField hB) hE D.Y⟩
  · let b : centerSubring X.C₃ := ⟨⟨f, mem_of_mem_centerRing X.C₃ hf⟩, hf⟩
    have hfb : f = IntermediateField.inclusion le_sup_left (b : K) := Subtype.ext rfl
    rw [hfb, D.point_apply_base]
    obtain ⟨h1, h2⟩ := norm_baseEmbedding_sub_lt_one_and_le_one D b
    refine ⟨h2, fun hlt => ?_, h1⟩
    have e : D.Q₀ (b : K) = (D.Q₀ (b : K) - ((b : K) : Ω)) + ((b : K) : Ω) := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 hlt)
  · have hx : X.C₃.x i ∈ K := mem_of_mem_centerRing X.C₃ (X.C₃.x_mem i).1
    have hfb : f = IntermediateField.inclusion le_sup_left (⟨X.C₃.x i, hx⟩ : K) := Subtype.ext hf
    rw [hfb, D.point_apply_base]
    exact norm_baseEmbedding_monomialCoords D i hx
  · rw [(transcendental_gaussVariable_and_rationalRank_eq hB D hK).2]
    exact le_antisymm (rationalRank_embedding_fieldRange_le hB hT hG hL D hK) (add_one_le_rationalRank_embedding_fieldRange hB D hK)
  · obtain ⟨ρ, hρ, h⟩ := exists_lt_one_norm_baseEmbedding_sub_le hB D
    refine ⟨ρ, hρ, fun f hf => ?_⟩
    let b : centerSubring X.C₃ := ⟨⟨f, mem_of_mem_centerRing X.C₃ hf⟩, hf⟩
    have hfb : f = IntermediateField.inclusion le_sup_left (b : K) := Subtype.ext rfl
    rw [hfb, D.point_apply_base]
    exact h b

theorem exists_pushedValuation_isGaussTuple [CompleteSpace Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω] (hB : IsLargeHahnField k Ω) (hT : PresentedFunctionTateExpansion.{u})
    (hG : RestrictedPowerSeriesGaussNorm.{u}) (X : ChartTower p K a FF ℓA) (hK : IsValuedFunctionFieldOverGround κg K) (hE : HasLocalMonomialization κg (normValuation Ω) K) (M : IntermediateField k Ω)
    (hM : IsSmall M) :
    ∃ Y : PushedValuation X, PushedHasSmallerCorank Y ∧ PushedTransportsPoints Y ∧
      IsGaussTuple (normValuation Ω) (M ⊔ adjoinTuple K a).val (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) (Fin.append ![Y.ru] 1) := by
  have hL : HenselianFunctionValuesMemHenselization k Ω := henselianFunctionValuesMemHenselization (isTrivialOn_normValuation_of_isLargeHahnField hB)
  obtain ⟨D⟩ := nonempty_pushedPointData_sup_adjoinTuple hB hT hG hL X hK M hM
  exact ⟨D.Y, pushedHasSmallerCorank_point hB hT hG hL D hK hE, pushedTransportsPoints hB hT hL D, D.hgauss⟩

end PushedPoint

theorem existsPushedValuation_of_tateExpansion_gaussNorm (hT : PresentedFunctionTateExpansion.{u}) (hG : RestrictedPowerSeriesGaussNorm.{u}) : ExistsPushedValuation.{u} := by
  intro k κ _ _ _ _ _ p _ _ hinf κg K N a n FF nA ℓA X hK hE _ _ M hM
  have hBig := (Desingularization.LogResolution.AdditiveWords.hahnFieldIsLargeComplete k κ p hinf).1
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  exact PushedPoint.exists_pushedValuation_isGaussTuple hBig hT hG X hK hE M hM

theorem existsPushedValuation : ExistsPushedValuation.{u} := existsPushedValuation_of_tateExpansion_gaussNorm presentedFunctionTateExpansion restrictedPowerSeriesGaussNorm

end Desingularization.LogResolution.PushedBall
