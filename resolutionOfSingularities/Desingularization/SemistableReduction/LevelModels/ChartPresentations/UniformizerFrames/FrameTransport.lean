import Desingularization.SemistableReduction.LocalDominatingModels.FrameTransport
import Desingularization.SemistableReduction.LocalDominatingModels.NormCalculus
import Desingularization.SemistableReduction.LocalDominatingModels.FamilyResults
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.StableChains
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChartFamily
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChainLifting
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.StrictlyStableIdealExtension
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.GluedCharts.Restriction
import Desingularization.SemistableReduction.Patching.SncChartsAndGluing
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.GlobalPresentations.LogBlowupsAndTaylorIdeals
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.CentersOnNormalizedBlowups.SemistableReductionHypotheses
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.UniformizerFrames.LocalizedFrameCompatibility
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.UniformizerFrames.UniformizerFrame
import Desingularization.SemistableReduction.LocalDominatingModels.LocalDominatingModels
import Desingularization.SemistableReduction.LocalDominatingModels.LocalizedFrames
import Desingularization.CubePatching.PointwiseToGerm
import Desingularization.SemistableReduction.ProjectiveResolution.ProjectiveResolutionPrimeChar
namespace Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame
open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations hiding PresentationChain PresentationChain.CodimLE PresentationChain.IsGaussPoint PresentationChain.IsStable PresentationChain.IsPresentationWordAt ChainLiftsToBlowup CodimLEBlowupAndUnitIdeal PresentationFamily PresentationFamily.presentationsAt
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
open Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses hiding BlowupCompositionStable ExistsIdealSeeingOnRegion Hypotheses
open Desingularization.SemistableReduction.BlowupFamilies.SemistableCenters.PrincipalizingMonomialBlowup
universe u
namespace FrameTransport
open Desingularization.SemistableReduction.Cubes.ExistsLocalization
variable {k : Type u} [Field k]

theorem isLocalSubalgebra_of_mem (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W)
    {R : Subalgebra k K} (h : R ∈ W) : BirationalAlgebra.IsLocalSubalgebra R := by
  obtain ⟨⟨s, -, -, -, hs⟩, -⟩ := hW
  rw [hs] at h
  simp only [Set.mem_iUnion] at h
  obtain ⟨A, -, hA⟩ := h
  exact (hB.spec_iff.1 hA).1

theorem pullback_congr {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} {J J' : Desingularization.LogRegularModels.IdealSheaf k K}
    (h : ∀ R ∈ W, J R = J' R) : Desingularization.LogRegularModels.pullback W J = Desingularization.LogRegularModels.pullback W J' := by
  funext R'
  unfold Desingularization.LogRegularModels.pullback
  congr 1
  ext f
  constructor
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, h R hR ▸ hf⟩
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, (h R hR).symm ▸ hf⟩

theorem isOpenSubspace_self (hV : BirationalAlgebra.NormalVarietyProperties k) {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) :
    Desingularization.LogRegularModels.IsOpenSubspace W W :=
  ⟨le_rfl, fun _ hR => hV.pt hW hR⟩

def transportChain {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F F' : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F V)
    (hG : F'.G = F.G) (hπ : ∀ R ∈ V, Desingularization.LogRegularModels.pullback F'.X F'.π R = Desingularization.LogRegularModels.pullback F.X F.π R) : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F' V where
  tor := c.tor
  isTor := by rw [hG]; exact c.isTor
  M := c.M
  πst := by
    intro m hm R hR p hp f hf
    rw [hπ R hR] at hf ⊢
    exact c.πst m hm R hR p hp f hf
  rad := by
    intro m hm i
    rcases c.rad m hm i with h | h
    · exact Or.inl h
    · refine Or.inr fun R hR => ?_
      have := h R hR
      unfold Desingularization.LogRegularModels.monomials at this ⊢
      rw [hπ R ((m.chart i).2.1 hR)]
      exact this
  commT := fun m hm R hR hv => c.commT m hm R hR (by rw [← hπ R hR]; exact hv)
  comm := c.comm.imp (fun h R hR hv => h R hR (by rw [← hπ R hR]; exact hv))
  vt := fun m hm R hR hv => c.vt m hm R hR (by rw [← hπ R hR]; exact hv)

end FrameTransport
