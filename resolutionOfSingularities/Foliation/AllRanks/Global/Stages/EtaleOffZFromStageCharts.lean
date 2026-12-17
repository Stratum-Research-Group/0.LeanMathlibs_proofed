import Foliation.AllRanks.Global.Stages.EtaleOffZLocal
import Foliation.AllRanks.Global.Stages.SystemChartLocalization

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def StageChartsAreEtaleCharts (Good : CoverGoodness k E) : Prop :=
  ∀ (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K)
    (CS : ChartSystem k E K) {ρ n : ℕ} (P : PresentationSystem K CS ρ n) (Yi : Model k K) (sys : StageSystem K CS n) (v : List ℚ)
    (j : Subalgebra k E → Set E) (e N' : ℕ) (c : IdealSheaf k K),
    StepHypotheses Good K F X π V Y CS P Yi sys v j e N' c → ∀ a, IsEtaleChart K (sys.charts K) (sys.chart K a)

theorem nextChartsEtaleOffZ_of_stageChartsAreEtaleCharts (Good : CoverGoodness k E) (hOld : StageChartsAreEtaleCharts Good) : NextChartsEtaleOffZ Good := by
  intro K F X π V Y CS ρ n P Yi sys v j e N' c hctx sys' hb a' Q hQ hoff
  have hOldE := hOld K F X π V Y CS P Yi sys v j e N' c hctx
  obtain ⟨hk, h0, -, -, hCP, -, hsys, hW, -, -, hj, hjZ, hc, -⟩ := hctx
  haveI := hk
  haveI := h0
  obtain ⟨hshape, -, -, -, -, -, -⟩ := hb
  obtain ⟨a, g, hgO, hg0, hEtB, hSyB, ph, hph, hph0, s, hs, heq⟩ := hshape a'
  have he : 0 < e := by
    obtain ⟨w, N, hw, hN, -, he, -⟩ := hj.2
    rw [he]
    exact Nat.mul_pos hw hN
  have hX : IsNormalVariety X := hCP.2.1
  obtain ⟨W, ⟨J', hJ'X, -, hWeq, -⟩, hYW⟩ := hW
  have hYX : ∀ R1 ∈ Yi, ∃ R2 ∈ X, Dominates R1 R2 := by
    intro R1 hR1
    have hR1W : R1 ∈ W := hYW.1 hR1
    rw [hWeq] at hR1W
    obtain ⟨R2, hR2, -, -, -, -, -, -, hd⟩ := hR1W
    exact ⟨R2, hR2, hd⟩
  have hWv : IsNormalVariety W := by
    rw [hWeq]; exact ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k).var hX hJ'X).1
  have hYv : Yi.Nonempty → IsNormalVariety Yi := fun hne => (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k).openVar (↥K) Yi W hWv hYW hne
  have hJO : ∀ p : Ideal (sys.chart K a), p.IsPrime → PrimeOffZ K X π (sys.chart K a) p →
      ∃ u ∈ j (awayE (sys.chart K a) g), u ∈ sys.chart K a ∧ u ∉ idealSet p := by
    intro p hp hoffp
    have hnot : ¬ (j (sys.chart K a) ⊆ idealSet p) := fun hsub => hjZ a p hp hsub hoffp
    obtain ⟨u, hu, hup⟩ := Set.not_subset.1 hnot
    obtain ⟨I, hI⟩ := (hj.1.1 (sys.chart K a) (hOldE a) (isSystemChart_member K (sys.charts K) a)).1
    have huO : u ∈ sys.chart K a := by
      rw [hI] at hu
      obtain ⟨u', -, rfl⟩ := hu
      exact u'.2
    have hjB := hj.1.2.1.1 (sys.chart K a) (hOldE a) (isSystemChart_member K (sys.charts K) a) g hgO hg0
    refine ⟨u, ?_, huO, hup⟩
    rw [hjB]
    exact subset_spanIn_self _ _ hu
  have hJB : j (awayE (sys.chart K a) g) ⊆ awayE (sys.chart K a) g := by
    obtain ⟨I, hI⟩ := (hj.1.1 _ hEtB hSyB).1
    rw [hI]
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  exact etaleOffZ_local K hX hYX hYv hc.1 (coarseIdeal_unit_offZ K hjZ hc) (sys.chart K a) (awayE (sys.chart K a) g)
    (sys'.chart K a') (j (awayE (sys.chart K a) g)) ph s g e hgO hg0 rfl hEtB.1 hJB hph hph0 he hs heq
    (fun p hp => hsys.2.1.1 a p hp) (fun p hp hoffp => hsys.2.2.1 a p hp hoffp) hJO Q hQ hoff

end Foliation.AllRanks.Global.Stages

end
