import Desingularization.SemistableReduction.Patching.NormalizedBlowupCenter
import Desingularization.SemistableReduction.Patching.MonomialSubmodule
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChartFamily
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChainLifting
import Desingularization.SemistableReduction.Patching.SncChartsAndGluing
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.GlobalPresentations.LogBlowupsAndTaylorIdeals
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.CentersOnNormalizedBlowups.SemistableReductionHypotheses
namespace Desingularization.SemistableReduction.BlowupFamilies.SemistableCenters.PrincipalizingMonomialBlowup
open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.GermFamilies
open Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
open Submodule
open Desingularization.SemistableReduction.BallPresentations hiding PresentationChain PresentationChain.CodimLE PresentationChain.IsGaussPoint PresentationChain.IsStable PresentationChain.IsPresentationWordAt ChainLiftsToBlowup CodimLEBlowupAndUnitIdeal PresentationFamily PresentationFamily.presentationsAt
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j}

theorem spanIn_one (R : Subalgebra k K) : Desingularization.LogRegularModels.spanIn R {1} = (R : Set K) := by
  ext x
  refine ⟨fun h => mem_of_mem_span_of_subset (S := R) (by simp) x h, fun h => mem_span_singleton.2 ⟨⟨x, h⟩, mul_one x⟩⟩

theorem exists_finite_spanIn_eq_of_isCoherentIdeal {W : Desingularization.LogRegularModels.Model k K} (hW : F.G.IsCoveredByInvariantCharts W) {J} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J) {R} (hR : R ∈ W) :
    ∃ T : Set K, T.Finite ∧ T ⊆ R ∧ (∃ f ∈ T, f ≠ 0) ∧ J R = Desingularization.LogRegularModels.spanIn R T := by
  obtain ⟨A, a, -, b, c⟩ := hW R hR
  obtain ⟨T, t1, t2, t3, t4⟩ := hJ A a c
  refine ⟨T, t1, t2.trans ?_, t3, t4 R b⟩
  obtain ⟨p, -, rfl⟩ := b
  exact le_localizationAt A p

theorem subset_of_isCoherentIdeal {W : Desingularization.LogRegularModels.Model k K} (hW : F.G.IsCoveredByInvariantCharts W) {J} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J) {R} (hR : R ∈ W) : J R ⊆ R := by
  obtain ⟨T, -, a, -, e⟩ := exists_finite_spanIn_eq_of_isCoherentIdeal hW hJ hR
  rw [e]; exact mem_of_mem_span_of_subset a

end Desingularization.SemistableReduction.BlowupFamilies.SemistableCenters.PrincipalizingMonomialBlowup
