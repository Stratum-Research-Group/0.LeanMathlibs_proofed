import Desingularization.SemistableReduction.SncBlowups.FrameLocalizationBoundary
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.GaussPointPrincipalizationDefs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals.LocalizationPreserves
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.SingularLocusIdeals
universe u
variable {k : Type u} [Field k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.LocalizationPreserves.mem_and_one_mem_of_one_mem_pullback (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {J φ : Desingularization.LogRegularModels.IdealSheaf k A.K}
    {F' : Desingularization.LogRegularModels.TorusInvariantPair k A.K A.j} (hop : F'.X ⊆ Desingularization.LogRegularModels.normalizedBlowup A.space J) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal A.space J) (hφ : Desingularization.LogRegularModels.IsCoherentIdeal A.space φ)
    (hiso : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsIsoOffLocus A φ J) {R : Subalgebra k A.K} (hR : R ∈ F'.X) (h1 : (1 : A.K) ∈ Desingularization.LogRegularModels.pullback A.space φ R) :
    R ∈ A.space ∧ (1 : A.K) ∈ φ R := by
  obtain ⟨hRl, R₁, hR₁, hd⟩ := isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup hB (hop hR)
  have h1' := one_mem_of_one_mem_pullback_of_dominates hB hV hI A.F.var hφ hRl hR₁ hd h1
  have heq : R = R₁ :=
    hV.dom_eq (hN.var A.F.var hJ).1 (hop hR) (hiso R₁ hR₁ h1') hRl (dominates_refl R) hd
  subst heq
  exact ⟨hR₁, h1'⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.LocalizationPreserves.one_mem_pullback_of_one_mem (hI : CoherentIdealProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {φ : Desingularization.LogRegularModels.IdealSheaf k A.K} (hφ : Desingularization.LogRegularModels.IsCoherentIdeal A.space φ) {R : Subalgebra k A.K}
    (hR : R ∈ A.space) (h1 : (1 : A.K) ∈ φ R) : (1 : A.K) ∈ Desingularization.LogRegularModels.pullback A.space φ R := by
  rw [hI.pull_self A.F.var hφ hR]
  exact h1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.LocalizationPreserves.boundaryIdeal_eq_of_isFrameLocalization (hI : CoherentIdealProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {J : Desingularization.LogRegularModels.IdealSheaf k A.K} {F' : Desingularization.LogRegularModels.TorusInvariantPair k A.K A.j} {c' : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F' F'.X}
    (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsFrameLocalization A.F F' A.c c' J) {R : Subalgebra k A.K} (hR : R ∈ F'.X) (hRX : R ∈ A.space) :
    F'.π R = A.F.π R := by
  rw [hL.π_eq R hR, hI.pull_self A.F.var A.F.idl hRX]

end Desingularization.SemistableReduction.SingularLocusIdeals.LocalizationPreserves
