import Foliation.AllRanks.Global.Stages.NextChartFractionsAtPrime
import Foliation.AllRanks.Global.Stages.EtaleOffZFromStageCharts
import Foliation.AllRanks.Global.Stages.CoarseIdealStep
import Foliation.AllRanks.Global.Stages.SystemChartLocalization

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem nextChartFractionsOfIntegralClosure_of_stageChartsAreEtaleCharts (Good : CoverGoodness k E) (hOld : StageChartsAreEtaleCharts Good) : NextChartFractionsOfIntegralClosure Good := by
  intro K F X π V Y CS ρ n P Yi sys v j e N' c hctx sys' hb a1 Q1 hQ1 R1 hR1 hlo x hx
  obtain ⟨hk, -, -, -, hCP, -, hsys, hW, -, -, hj, -, hc, -⟩ := id hctx
  have := hk
  obtain ⟨a0, g, hg, hg0, -, -, φ, hφ, hφ0, s, -, heq⟩ := hb.1 a1
  have hAEt : IsEtaleChart K (sys.charts K) (sys.chart K a0) := hOld K F X π V Y CS P Yi sys v j e N' c hctx a0
  have hASy : IsSystemChart K (sys.charts K) (sys.chart K a0) := isSystemChart_member K (sys.charts K) a0
  have hJ : j (awayE (sys.chart K a0) g) = spanIn (awayE (sys.chart K a0) g) (j (sys.chart K a0)) :=
    hj.1.2.1.1 _ hAEt hASy g hg hg0
  have hjA : j (sys.chart K a0) ⊆ sys.chart K a0 := by
    obtain ⟨I, hI⟩ := (hj.1.1 _ hAEt hASy).1
    rw [hI]; rintro _ ⟨y, -, rfl⟩; exact y.2
  have hX : IsNormalVariety X := hCP.2.1
  obtain ⟨W, ⟨J', hJ'X, -, hWeq, -⟩, hYW⟩ := hW
  have hWv : IsNormalVariety W := by rw [hWeq]; exact ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k).var hX hJ'X).1
  have hsep : ∀ (B : Subalgebra k E) (Q : Ideal B), Q.IsPrime → ∀ R ∈ Yi, ∀ R' ∈ Yi,
      LiesOverPoint K B Q R → LiesOverPoint K B Q R' → R = R' :=
    fun B Q hQ R hR R' hR' h1 h2 => liesOver_unique_of_isVariety K hWv hYW.1 hQ hR hR' h1 h2
  have hKL := (newChartFractionFieldFinite_holds Good K F X π V Y CS P Yi sys v j e N' c hctx sys' hb a1).1
  exact rootChart_fractionsOfIntegralClosure_at_prime K Yi c hc.2.1 (sys.chart K a0) hg hg0 (j (sys.chart K a0)) (j (awayE (sys.chart K a0) g))
    hjA hJ hφ hφ0 (sys'.chart K a1) heq hsep (fun Q hQ => hsys.2.1.1 a0 Q hQ) (hsys.2.2.2.2.2.1 a0)
    (hc.2.2.2.2 a0) hKL Q1 hQ1 R1 hR1 hlo x hx

theorem nextLocalRingsFromIntegralClosure_of_stageChartsAreEtaleCharts (Good : CoverGoodness k E) (hOld : StageChartsAreEtaleCharts Good) : NextLocalRingsFromIntegralClosure Good :=
  nextLocalRingsFromIntegralClosure_of_nextChartFractionsOfIntegralClosure Good (nextChartFractionsOfIntegralClosure_of_stageChartsAreEtaleCharts Good hOld)

end Foliation.AllRanks.Global.Stages

end
