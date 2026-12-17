import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SncBlowups.CubeLocalUniformization
import Desingularization.SemistableReduction.SncBlowups.ChartLocalization
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations
universe u
namespace ExistsLiftToGaussExtension
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)
end ExistsLiftToGaussExtension

theorem existsRegularDescendingFromPushed_of_chartComesFromInvariantBlowup {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (hB : SubalgebraSpectrumProperties k) (hR : RegularChartLogCoordCorrespondence k) (hKD : PreservesCoeffsDescendsToSpecialization k)
    (hChartFromBlowup : ChartComesFromInvariantBlowup k) : ExistsRegularDescendingFromPushed k := by
  intro K _ _ η η₁ R ψ C₁ p hη hη₁ hRpt hηR hpR hp0 hkeep hsc hg hden hmon hpx hk1
  have hmem : ∀ y : K, y ∈ η.R := fun y => by rw [hη]; exact Algebra.mem_top
  obtain ⟨A, hA, hRA⟩ := hRpt
  have hAR := ExistsLiftToGaussExtension.le_of_mem_spec hRA
  have hfr : ∀ f ∈ η.R, ∃ b ∈ R, Desingularization.LogRegularModels.IsUnitIn η.R b ∧ f * b ∈ R := by
    intro f _
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA.2.1 f
    refine ⟨b, hAR hb, ⟨hmem b, hb0, hmem _⟩, ?_⟩
    rw [div_mul_cancel₀ _ hb0]
    exact hAR ha
  obtain ⟨T, s, z, j, C', -, -, -, -, -, -, -, -, hz, hC1z, -, -, hden', ⟨hr, hxr⟩, hsat, hmono⟩ :=
    hChartFromBlowup η η₁ R [ψ] ψ C₁ p ⟨A, hA, hRA⟩ hηR ⟨hmem p, hp0, hmem _⟩ hfr (List.mem_singleton_self _)
      (fun q hq => by rw [List.mem_singleton.1 hq]; exact ⟨hkeep, hsc, hk1⟩) hη₁ hg hden hpR hmon hpx
  subst hz
  refine ⟨C', hden', hsat, hmono, fun τ hτ hk hc => ?_⟩
  exact ChartAtGaussExtOfPushedChart.preservesChart_of_localization hB hR hKD C' C₁ R p τ hτ hden'.1 hC1z (hden'.1 hpR) hp0 hsat hmono hden' hr hxr hk hc
end Desingularization.SemistableReduction.SingularLocusIdeals
