import Foliation.Curves.Local.Uniformization.IntegralOverChartParams
import Foliation.Curves.Local.Uniformization.ChartPolynomialLocalization
import Foliation.Curves.Local.Uniformization.ChartRingLocalIndEtale
import Foliation.Curves.Local.Derivations.LocalTheoryComplete

universe u

namespace Foliation.Curves.Local.Uniformization

open Derivations Uniformization IsLocalRing

section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

theorem chartRingOverLocalRing_eq_chartRingAsLocalRingSubalgebra (hC7 : ChartRingsRegularHenselisation K F) (hT : T.IsBlockTower F) {c : TowerChart F T} (hc : c.IsTowerChart)
    (hPR : ∀ z ∈ chartLocalRing c, z ∈ c.stageRing T.numBlocks) : chartRingOverLocalRing hC7 hT hc = chartRingAsLocalRingSubalgebra c hPR := by
  ext x; exact Iff.rfl

end

theorem forallChartEssEtaleInterHypotheses_of_unramified (hE29 : Algebra.UnramifiedOverNormalIsEssentiallyEtale.{u}) (hComp : Algebra.EssentiallyEtaleTrans.{u}) :
    ForallChartEssEtaleInterHypotheses.{u} := by
  intro k Ω _ _ _ _ K F T K₀ _ _ ι D₀ ν₀ c G D γ Φ₀ h5
  have hstd := h5.isStandardFramedSetup
  have hc := h5.descentConditions.isChart
  have hT := h5.descentConditions.isTower
  have : CharZero k := hstd.1.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hL1, -⟩ := allStatements_of_std K F hstd
  have hreg := isRegularLocalRing_chartLocalRing hstd hL1 hT hc
  have hic := isIntegrallyClosed_chartLocalRing hstd hL1 hT hc
  have hPR := mem_R_of_mem_chartLocalRing h5.chartRingsRegularHenselisation hT hc
  have hKK := chartFunctionField_le_chartGaloisField h5
  obtain ⟨Kt, hKt, hfin⟩ := exists_finiteDimensional_chartGaloisField_over_chartFunctionField h5
  have hKte : Kt = IntermediateField.extendScalars hKK := by
    apply SetLike.coe_injective; rw [hKt]; rfl
  rw [hKte] at hfin
  obtain ⟨-, hH, -, -, -, -, hicR, -⟩ := (h5.chartRingsRegularHenselisation T hT c hc).2 T.numBlocks le_rfl
  have hind := R_localIndEtale hE29 hComp hstd hL1 h5.chartRingsRegularHenselisation hT hc
  rw [chartRingOverLocalRing_eq_chartRingAsLocalRingSubalgebra h5.chartRingsRegularHenselisation hT hc hPR] at hind
  exact chartEssEtaleInterHypotheses_of_ringFacts c hreg hic (chartLocalRing_le_chartFunctionField c) (exists_frac_chartLocalRing c) hPR hKK hfin
    (isLocalRing_of_isDominatedLocalSubring hH.1) hicR hind (exists_frac_ring_of_mem_chartGaloisField hstd h5.valueGroupAndRankBounds h5.descentConditions)

theorem forallChartGaloisRingLeIntegralClosureLocalization_of_unramified (hE29 : Algebra.UnramifiedOverNormalIsEssentiallyEtale.{u}) (hE30 : Algebra.UnramifiedIffLeInertiaField.{u})
    (hComp : Algebra.EssentiallyEtaleTrans.{u}) : ForallChartGaloisRingLeIntegralClosureLocalization.{u} := by
  intro k Ω _ _ _ _ K F T K₀ _ _ ι D₀ ν₀ c G D γ Φ₀ h5 _ _
  have hstd := h5.isStandardFramedSetup
  have hc := h5.descentConditions.isChart
  have hT := h5.descentConditions.isTower
  have : CharZero k := hstd.1.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hL1, -⟩ := allStatements_of_std K F hstd
  have hreg := isRegularLocalRing_chartLocalRing hstd hL1 hT hc
  have hic := isIntegrallyClosed_chartLocalRing hstd hL1 hT hc
  have hPR := mem_R_of_mem_chartLocalRing h5.chartRingsRegularHenselisation hT hc
  have hKK := chartFunctionField_le_chartGaloisField h5
  obtain ⟨Kt, hKt, hfin⟩ := exists_finiteDimensional_chartGaloisField_over_chartFunctionField h5
  have hKte : Kt = IntermediateField.extendScalars hKK := by
    apply SetLike.coe_injective; rw [hKt]; rfl
  rw [hKte] at hfin
  obtain ⟨-, hH, -, -, -, -, hicR, -⟩ := (h5.chartRingsRegularHenselisation T hT c hc).2 T.numBlocks le_rfl
  have hind := R_localIndEtale hE29 hComp hstd hL1 h5.chartRingsRegularHenselisation hT hc
  rw [chartRingOverLocalRing_eq_chartRingAsLocalRingSubalgebra h5.chartRingsRegularHenselisation hT hc hPR] at hind
  intro s hs
  obtain ⟨a, haK, b, hbK, ha, hb, hb0, hb1, hsb⟩ :=
    chartGaloisRingLeIntegralClosureLocalization_of_ringFacts hstd c hc hreg hic (chartLocalRing_le_chartFunctionField c) (exists_frac_chartLocalRing c) hPR hKK hfin hH.1 hicR hind
      (exists_frac_ring_of_mem_chartGaloisField hstd h5.valueGroupAndRankBounds h5.descentConditions) hE29 hE30 (s : Ω) s.2 hs
  refine ⟨⟨a, haK⟩, ⟨b, hbK⟩, fun h => hb0 (congrArg Subtype.val h), hb1, ?_,
    isIntegral_adjoin_chartParamSet_of_isIntegral hKK (z := ⟨a, haK⟩) ha, isIntegral_adjoin_chartParamSet_of_isIntegral hKK (z := ⟨b, hbK⟩) hb⟩
  apply Subtype.ext
  show (s : Ω) = a / b
  rw [eq_div_iff hb0, hsb]

end Foliation.Curves.Local.Uniformization
