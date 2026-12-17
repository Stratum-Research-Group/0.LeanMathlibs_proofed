import Foliation.AllRanks.Global.Stages.LiesOverLocal

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def LocalIntegralClosureRelationOnStageCharts (Good : CoverGoodness k E) : Prop :=
  ∀ (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K)
    (CS : ChartSystem k E K) {ρ n : ℕ} (P : PresentationSystem K CS ρ n) (Yi : Model k K) (sys : StageSystem K CS n) (v : List ℚ)
    (j : Subalgebra k E → Set E) (e N' : ℕ) (c : IdealSheaf k K),
    StepHypotheses Good K F X π V Y CS P Yi sys v j e N' c →
    ∀ a (Q : Ideal (sys.chart K a)), Q.IsPrime → ∀ R ∈ Yi, LiesOverPoint K (sys.chart K a) Q R →
      (∀ f ∈ c R, (f : E) ∈ integralClosureIdeal (locE (sys.chart K a) Q)
        (((Submodule.span (locE (sys.chart K a) Q) (j (sys.chart K a))) ^ N' :
          Submodule (locE (sys.chart K a) Q) E) : Set E)) ∧
      (∀ F ∈ j (sys.chart K a), F ^ N' ∈ integralClosureIdeal (locE (sys.chart K a) Q) ((fun f : K => (f : E)) '' c R))

theorem nextChartPrimesLieOver_of_integralClosureRel (Good : CoverGoodness k E) (hLIC : LocalIntegralClosureRelationOnStageCharts Good) : NextChartPrimesLieOver Good := by
  intro K F X π V Y CS ρ n P Yi sys v j e N' c hctx sys' hb a' Q hQ
  have hL := hLIC K F X π V Y CS P Yi sys v j e N' c hctx
  have hOldE := stageChartsAreEtaleCharts Good K F X π V Y CS P Yi sys v j e N' c hctx
  obtain ⟨hk, h0, -, -, hCP, -, hsys, hW, -, -, hj, -, hc, -⟩ := hctx
  haveI := hk
  haveI := h0
  obtain ⟨hshape, -, -, -, -, -, -⟩ := hb
  obtain ⟨a, g, hgO, hg0, hEtB, hSyB, ph, hph, hph0, s, hs, heq⟩ := hshape a'
  have hX : IsNormalVariety X := hCP.2.1
  obtain ⟨W, ⟨J', hJ'X, -, hWeq, -⟩, hYW⟩ := hW
  have hWv : IsNormalVariety W := by
    rw [hWeq]; exact ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k).var hX hJ'X).1
  have hYv : Yi.Nonempty → IsNormalVariety Yi := fun hne => (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k).openVar (↥K) Yi W hWv hYW hne
  have hJB : j (awayE (sys.chart K a) g) ⊆ awayE (sys.chart K a) g := by
    obtain ⟨I, hI⟩ := (hj.1.1 _ hEtB hSyB).1
    rw [hI]
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  have hjB := hj.1.2.1.1 (sys.chart K a) (hOldE a) (isSystemChart_member K (sys.charts K) a) g hgO hg0
  exact liesOverPoint_local K (N' := N') hYv hc.1 (sys.chart K a) (awayE (sys.chart K a) g) (sys'.chart K a')
    (j (sys.chart K a)) (j (awayE (sys.chart K a) g)) ph s g rfl hEtB.2.1 hJB hjB hph hph0 heq
    (fun p hp => hsys.2.1.1 a p hp) (fun p hp R hR hlo => hL a p hp R hR hlo) Q hQ

end Foliation.AllRanks.Global.Stages

end
