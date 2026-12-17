import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AdjoinImage
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.DenseValueGroup
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldToricCharts
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
namespace PushedChart
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem memIdealSpanSupMaximalIdealOfBase_maxIdealGenerators {R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} {r c : ℕ} {x0 : Ω} {x : Fin r → Ω} {y : Fin c → Ω} {f : Ω}
    (h : MemIdealSpanSupMaximalIdealOfBase R (Sum.elim (fun _ : Fin 1 => x0) (Sum.elim x y)) f) : MemIdealSpanSupMaximalIdealOfBase R (ValuationCharts.maxIdealGenerators x0 x y) f := by
  obtain ⟨ϖ, a₀, a, hϖ, ha₀, ha, rfl⟩ := h
  refine ⟨ϖ, a₀, Sum.elim (fun _ => a (Sum.inl 0)) (fun j => a (Sum.inr j)), hϖ, ha₀, ?_, ?_⟩
  · rintro (u | j)
    · exact ha _
    · exact ha _
  · simp [ValuationCharts.maxIdealGenerators, Fintype.sum_sum_type]

theorem existsImageChart_of_rationalRankImageEq_of_isRegular (hR : RationalRankImageEq (X := X) (Y := Y)) (hG : ImageRingIsRegularAtCenter (X := X) (Y := Y)) :
    ExistsPushedChart (X := X) (Y := Y) := by
  classical
  intro Z j hj hZ A₂ C₂' A₂' hC2 H₀ hGen
  obtain ⟨hB, -, hΩ, hk, -⟩ := id hZ
  have := hΩ; have := hk
  obtain ⟨H, hH⟩ := hG Z j hj hZ A₂ C₂' A₂' hC2 H₀ hGen
  obtain ⟨HR, hHR⟩ := hR Z j hj hZ A₂ C₂' A₂' hC2 H₀ hGen
  refine ⟨H ∪ H₀ ∪ HR, fun c ϑ hT hK => ?_⟩
  have hK1 : PreservesNormsOn Z H ϑ := fun h hh => hK h (by simp [hh])
  have hK0 : PreservesNormsOn Z H₀ ϑ := fun h hh => hK h (by simp [hh])
  have hK2 : PreservesNormsOn Z HR ϑ := fun h hh => hK h (by simp [hh])
  obtain ⟨π, x0, x, c', s', y, W, hx, hvi, hπ0, hπ1, hprod, hx0, hx0n, hxm, hy, hW, hm, hWi, hs, hd⟩ := hH c ϑ hT hK1
  have hr : Z.R₁.r = rationalRank k (restrictValuation (normValuation Ω) ϑ.fieldRange) := (hHR c ϑ hT hK2).symm
  obtain ⟨C, hCR, hxy, -⟩ := ValuationCharts.GroundFields.chartExistsOfParameters hB.ground ϑ.fieldRange _ Z.R₁.r c' s' π x0 x y W (isAffineModelImageGenerators Z H₀ hGen ϑ hK0)
    hπ0 (by rw [normValuation_apply, ← NNReal.coe_lt_coe, coe_nnnorm]; simpa using hπ1) hprod
    ⟨hx0, by rw [normValuation_apply, ← NNReal.coe_lt_coe, coe_nnnorm]; simpa using hx0n⟩
    (fun i => ⟨(hxm i).1, by rw [normValuation_apply, ← NNReal.coe_lt_coe, coe_nnnorm]; simpa using (hxm i).2⟩)
    (fun j => ⟨(hy j).1, by rw [normValuation_apply, ← NNReal.coe_lt_coe, coe_nnnorm]; simpa using (hy j).2⟩) hW
    (fun f hf h1 => memIdealSpanSupMaximalIdealOfBase_maxIdealGenerators (hm f hf (by rw [normValuation_apply] at h1; exact_mod_cast h1))) hvi hWi hr hs hd
  obtain ⟨hrr, -, hxe, -⟩ := hxy
  refine ⟨C, ?_, hrr, fun i => ?_⟩
  · show (C.R : Set Ω) = _
    rw [hCR]; rfl
  · rw [hxe i]; exact hx _

theorem existsChartAtCenterOfImage_of_chart_of_henselization (hC : ExistsPushedChart (X := X) (Y := Y)) (hD : PushedChartHasMonomialDenominators (X := X) (Y := Y)) (hL : MemHenselizationPushedChart (X := X) (Y := Y)) :
    ExistsChartAtCenterOfImage (X := X) (Y := Y) := by
  classical
  intro Z j hj hB hc hΩ hk hIF hVF hGa A₂ C₂' A₂' hA₂ hC₂ hP hx hx0 h1' h2'
  have hZ : AmbientHypotheses Z := ⟨hB, hc, hΩ, hk, hIF⟩
  obtain ⟨H₀, hG⟩ := existsGenerators Z
  obtain ⟨H1, h1⟩ := hC Z j hj hZ A₂ C₂' A₂' ⟨hA₂, hC₂, hP, hx, hx0⟩ H₀ hG
  obtain ⟨H2, h2⟩ := hD Z j hj hZ H₀ hG
  obtain ⟨H3, h3⟩ := hL Z j hj hZ hVF hGa A₂ C₂' A₂' hA₂ hC₂ hP hx hx0 h1' h2' H₀ hG
  refine ⟨H₀, H1 ∪ H2 ∪ H3, hG, fun c ϑ hT hK => ?_⟩
  have k1 : PreservesNormsOn Z H1 ϑ := fun h hh => hK h (by simp [hh])
  have k2 : PreservesNormsOn Z H2 ϑ := fun h hh => hK h (by simp [hh])
  have k3 : PreservesNormsOn Z H3 ϑ := fun h hh => hK h (by simp [hh])
  obtain ⟨C', hR, hX⟩ := h1 c ϑ hT k1
  obtain ⟨l1, lx0, lx, ly, l4⟩ := h3 c ϑ hT k3 C' hR hX
  exact ⟨C', hR, hX, l1, lx0, lx, ly, h2 c ϑ hT k2 C' hR hX, l4⟩

theorem existsChartAtCenterOfImage_of_monomialDenominators (hR : RationalRankImageEq (X := X) (Y := Y)) (hG : ImageRingIsRegularAtCenter (X := X) (Y := Y)) (hD : PushedChartHasMonomialDenominators (X := X) (Y := Y))
    (hL : MemHenselizationPushedChart (X := X) (Y := Y)) : ExistsChartAtCenterOfImage (X := X) (Y := Y) :=
  existsChartAtCenterOfImage_of_chart_of_henselization (existsImageChart_of_rationalRankImageEq_of_isRegular hR hG) hD hL

end PushedChart
end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
