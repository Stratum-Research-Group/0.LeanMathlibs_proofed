import Desingularization.SemistableReduction.StableCharts.AdjoinImageAffineModel
import Desingularization.SemistableReduction.StableCharts.DenseValueGroup
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBaseCharts
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace Specialization
namespace RationalRankCharts
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem existsChartLocalizationAtCenter_of_ratRankEq (hR : RatRankEq (X := X) (Y := Y)) (hG : ExistsRegularParameters (X := X) (Y := Y)) :
    ExistsMonomialChartOfIsSpecializationMap (X := X) (Y := Y) := by
  classical
  intro Z j hj hZ A₂ C₂' A₂' hC2 H₀ hGen
  obtain ⟨hB, -, hΩ, hk, -⟩ := id hZ
  have := hΩ; have := hk
  have hw : ImmediateExtensions.IsTrivialOnBase k Ω (normValuation Ω) := NormValuation.isTrivialOnBase_of_largeField hB
  obtain ⟨H, hH⟩ := hG Z j hj hZ A₂ C₂' A₂' hC2 H₀ hGen
  obtain ⟨HR, hHR⟩ := hR Z j hj hZ A₂ C₂' A₂' hC2 H₀ hGen
  refine ⟨H ∪ H₀ ∪ HR, fun c ϑ hT hK => ?_⟩
  have hK1 : PreservesNorms Z H ϑ := fun h hh => hK h (by simp [hh])
  have hK0 : PreservesNorms Z H₀ ϑ := fun h hh => hK h (by simp [hh])
  have hK2 : PreservesNorms Z HR ϑ := fun h hh => hK h (by simp [hh])
  obtain ⟨x, c', s', y, W, hx, hvi, hxm, hy, hW, hm, hWi, hs, hd⟩ := hH c ϑ hT hK1
  have hr : Z.R₁.r = Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) ϑ.fieldRange) := (hHR c ϑ hT hK2).symm
  obtain ⟨C, hCR, hxy⟩ := Charts.TrivialOnBase.chartExistsOfParameters_of_isTrivialOnBase hw ϑ.fieldRange _ Z.R₁.r c' s' x y W (isAffineModelAdjoinImageOfPreservesNorms Z H₀ hGen ϑ hK0)
    (fun i => ⟨(hxm i).1, by rw [normValuation_eq_nnnorm, ← NNReal.coe_lt_coe, coe_nnnorm]; simpa using (hxm i).2⟩)
    (fun j => ⟨(hy j).1, by rw [normValuation_eq_nnnorm, ← NNReal.coe_lt_coe, coe_nnnorm]; simpa using (hy j).2⟩) hW hm hvi hWi hr hs hd
  obtain ⟨hrr, -, hxe, -⟩ := hxy
  refine ⟨C, ?_, hrr, fun i => ?_⟩
  · show (C.R : Set Ω) = _
    rw [hCR]; rfl
  · rw [hxe i]; exact hx _

theorem existsChartPushDown_of_existsChartLocalizationAtCenter (hC : ExistsMonomialChartOfIsSpecializationMap (X := X) (Y := Y)) (hD : ChartDenOverImageAffine (X := X) (Y := Y)) (hL : ProductChartMemLocalHenselization (X := X) (Y := Y)) :
    ExistsChartPushDown (X := X) (Y := Y) := by
  classical
  intro Z j hj hB hc hΩ hk hIF hVF hGa A₂ C₂' A₂' hA₂ hC₂ hP hx h1' h2'
  have hZ : AmbientHypotheses Z := ⟨hB, hc, hΩ, hk, hIF⟩
  obtain ⟨H₀, hG⟩ := existsGenerators Z
  obtain ⟨H1, h1⟩ := hC Z j hj hZ A₂ C₂' A₂' ⟨hA₂, hC₂, hP, hx⟩ H₀ hG
  obtain ⟨H2, h2⟩ := hD Z j hj hZ H₀ hG
  obtain ⟨H3, h3⟩ := hL Z j hj hZ hVF hGa A₂ C₂' A₂' hA₂ hC₂ hP hx h1' h2' H₀ hG
  refine ⟨H₀, H1 ∪ H2 ∪ H3, hG, fun c ϑ hT hK => ?_⟩
  have k1 : PreservesNorms Z H1 ϑ := fun h hh => hK h (by simp [hh])
  have k2 : PreservesNorms Z H2 ϑ := fun h hh => hK h (by simp [hh])
  have k3 : PreservesNorms Z H3 ϑ := fun h hh => hK h (by simp [hh])
  obtain ⟨C', hR, hX⟩ := h1 c ϑ hT k1
  obtain ⟨l1, l2, l4⟩ := h3 c ϑ hT k3 C' hR hX
  exact ⟨C', hR, hX, l1, l2, h2 c ϑ hT k2 C' hR hX, l4⟩

theorem existsChartPushDown_of_ratRankEq_of_chartDenOverImageAffine (hR : RatRankEq (X := X) (Y := Y)) (hG : ExistsRegularParameters (X := X) (Y := Y)) (hD : ChartDenOverImageAffine (X := X) (Y := Y))
    (hL : ProductChartMemLocalHenselization (X := X) (Y := Y)) : ExistsChartPushDown (X := X) (Y := Y) :=
  existsChartPushDown_of_existsChartLocalizationAtCenter (existsChartLocalizationAtCenter_of_ratRankEq hR hG) hD hL

end RationalRankCharts
end Specialization
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
