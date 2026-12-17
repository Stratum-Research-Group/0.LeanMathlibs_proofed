import Desingularization.SemistableReduction.SncBlowups.InvariantOpenClosureStable
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SncBlowups.DominationOfNormalizedBlowup
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChartFamily
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChainLifting
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.GluedCharts.Restriction
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.GluedCharts.ClosureAndGluingProperties
import Desingularization.SemistableReduction.Patching.SncChartsAndGluing
import Desingularization.SemistableReduction.GlobalPresentations.LogBlowupsAndTaylorIdeals
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.CentersOnNormalizedBlowups.SemistableReductionHypotheses
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.UniformizerFrames.LocalizedFrameCompatibility
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.UniformizerFrames.UniformizerFrame
import Desingularization.SemistableReduction.LocalDominatingModels.LocalDominatingModels
import Desingularization.SemistableReduction.LocalDominatingModels.LocalizedFrames
import Desingularization.CubePatching.PointwiseToGerm
import Desingularization.SemistableReduction.ProjectiveResolution.ProjectiveResolutionPrimeChar
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc
open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
open Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.Cubes hiding LocalizedFrame LocalizedFrame.ExistsIdealSeeingOnRegion LocalizedFrame.BoundsMutually LocalizedFrame.ExistsIdealSeeingOfLowerCodim LocalizedFrame.Point LocalizedFrame.ExistsIdealSeeingOfSmaller LocalizedFrame.IsStable LocalizedFrame.space LocalizedFrame.levelSet LocalizedFrame.CodimLE LocalizedFrame.effectiveDim LocalizedFrame.idealNorm LocalizedFrame.unitIdeal LocalizedFrame.rank LocalizedFrame.uniformizerIdeal IsFrameLocalization LocalizationProperties
open Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame
open Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
open Desingularization.SemistableReduction.BlowupFamilies.SemistableCenters.PrincipalizingMonomialBlowup
open Desingularization.SemistableReduction.SingularLocusIdeals.LocalizationPreserves hiding mem_integralClosureIdeal_of_mem normalizedBlowup_oneIdeal isPrincipalAt_oneIdeal
universe u

namespace UnitIdealBlowup
open Desingularization.SemistableReduction.SingularLocusIdeals.LocalizationPreserves
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isPrincipalAt_oneIdeal (R : Subalgebra k K) : IsPrincipalAt (oneIdeal : Desingularization.LogRegularModels.IdealSheaf k K) R := by
  refine ⟨1, Set.ext fun x => ?_⟩
  show x ∈ R ↔ x ∈ Submodule.span R {(1 : K)}
  rw [Submodule.mem_span_singleton]
  constructor
  · intro hx
    exact ⟨⟨x, hx⟩, by show x * 1 = x; exact mul_one x⟩
  · rintro ⟨a, rfl⟩
    show (a : K) * 1 ∈ R
    rw [mul_one]
    exact a.2

theorem normalizedBlowup_oneIdeal (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X)
    {π : Desingularization.LogRegularModels.IdealSheaf k K} (hπ : Desingularization.LogRegularModels.IsCoherentIdeal X π) : Desingularization.LogRegularModels.normalizedBlowup X oneIdeal = X := by
  have h1 : Desingularization.LogRegularModels.IsCoherentIdeal X oneIdeal := (hI.ops hπ hπ).2.2.2.2
  have hin : ∀ R ∈ X, R ∈ Desingularization.LogRegularModels.normalizedBlowup X oneIdeal := fun R hR => (hN.of_princ hX h1 hR).2 (isPrincipalAt_oneIdeal R)
  refine Set.ext fun R => ⟨fun hR => ?_, hin R⟩
  obtain ⟨hRl, R₁, hR₁, hd⟩ := isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup hB hR
  have : R = R₁ := hV.dom_eq (hN.var hX h1).1 hR (hin R₁ hR₁) hRl (dominates_refl R) hd
  exact this ▸ hR₁

end UnitIdealBlowup

end Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc
