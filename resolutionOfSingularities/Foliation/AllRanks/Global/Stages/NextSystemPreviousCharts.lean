import Foliation.AllRanks.Global.Stages.NormalizationFiniteType

noncomputable section

namespace Foliation.AllRanks.Global.Stages.NextSystem

open Desingularization.LogRegularModels Compat.Torification Resolution Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem points_local_integrallyClosed_fraction (Good : CoverGoodness k E) (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K)
    (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K) {ρ n : ℕ} (P : PresentationSystem K CS ρ n) (Yi : Model k K)
    (sys : StageSystem K CS n) (v : List ℚ) (j : Subalgebra k E → Set E) (e N' : ℕ) (c : IdealSheaf k K)
    (hctx : StepHypotheses Good K F X π V Y CS P Yi sys v j e N' c) :
    ∀ R ∈ Yi, IsLocalRing R ∧ IsIntegrallyClosed R ∧ IsFractionRing R K := by
  obtain ⟨hk, h0, -, -, hCP, -, -, hW, -⟩ := hctx
  haveI := hk
  haveI := h0
  have hX : IsNormalVariety X := hCP.2.1
  obtain ⟨W, ⟨J', hJ'X, -, hWeq, -⟩, hYW⟩ := hW
  have hWv : IsNormalVariety W := by
    rw [hWeq]; exact ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k).var hX hJ'X).1
  intro R hR
  have hYv : IsNormalVariety Yi := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k).openVar (↥K) Yi W hWv hYW ⟨R, hR⟩
  obtain ⟨A, hA, hRA, -⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k).pt hYv hR
  obtain ⟨hloc, -, -, -, hfr, hic, -⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).pt ⟨A, hA, hRA⟩
  exact ⟨(Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).loc_iff.1 hloc, hic, hfr⟩

theorem base_le_fracE_oldChart (Good : CoverGoodness k E) (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K)
    (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K) {ρ n : ℕ} (P : PresentationSystem K CS ρ n) (Yi : Model k K)
    (sys : StageSystem K CS n) (v : List ℚ) (j : Subalgebra k E → Set E) (e N' : ℕ) (c : IdealSheaf k K)
    (hctx : StepHypotheses Good K F X π V Y CS P Yi sys v j e N' c) :
    ∀ a (x : K), (x : E) ∈ IntermediateField.adjoin k (sys.chart K a : Set E) := by
  intro a x
  obtain ⟨-, hfr, -⟩ := stageChartsAreEtaleCharts Good K F X π V Y CS P Yi sys v j e N' c hctx a
  obtain ⟨p, hp, q, hq, -, hx⟩ := hfr x
  rw [hx]
  exact IntermediateField.div_mem _ (IntermediateField.subset_adjoin k _ hp) (IntermediateField.subset_adjoin k _ hq)

theorem finiteDimensional_oldChart (Good : CoverGoodness k E) (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K)
    (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K) {ρ n : ℕ} (P : PresentationSystem K CS ρ n) (Yi : Model k K)
    (sys : StageSystem K CS n) (v : List ℚ) (j : Subalgebra k E → Set E) (e N' : ℕ) (c : IdealSheaf k K)
    (hctx : StepHypotheses Good K F X π V Y CS P Yi sys v j e N' c) :
    ∀ a, FiniteDimensional K (IntermediateField.adjoin K (sys.chart K a : Set E)) := by
  intro a
  have hKE : Algebra.IsAlgebraic K E := hctx.2.2.2.1
  obtain ⟨⟨hFG, -⟩, -, -⟩ := stageChartsAreEtaleCharts Good K F X π V Y CS P Yi sys v j e N' c hctx a
  obtain ⟨T, hT⟩ := hFG
  have heq : IntermediateField.adjoin K (sys.chart K a : Set E) = IntermediateField.adjoin K (T : Set E) := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff, ← hT]
      intro x hx
      have hle : Algebra.adjoin k (T : Set E) ≤
          (IntermediateField.adjoin K (T : Set E)).toSubalgebra.restrictScalars k :=
        Algebra.adjoin_le (fun y hy => IntermediateField.subset_adjoin K _ hy)
      exact hle hx
    · exact IntermediateField.adjoin.mono K _ _ (by rw [← hT]; exact Algebra.subset_adjoin)
  rw [heq]
  exact IntermediateField.finiteDimensional_adjoin (fun x _ => (hKE.isAlgebraic x).isIntegral)

end Foliation.AllRanks.Global.Stages.NextSystem

end
