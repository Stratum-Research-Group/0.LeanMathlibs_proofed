import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.PrincipalAfterLogSteps
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.DominatingIdealOfAdmissible
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BaseInvertibleBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RadiusTorsorBoundaryPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LogBlowupTowerConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.UntiltPointsLiesOver
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.RegularLogBlowupDescent
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CubeTowerBoundaryIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.DominatingIdealsOnTower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BaseGeometryOfTower
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogBlowupTower end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogBlowupTower
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorTower end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorTower

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TowerLeafDescent
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution 
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogBlowupTower Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorTower
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TowerLeafDescent.windowHypothesis_congr {p : ℕ} [Fact p.Prime] {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} {eqv : PointSpace Λ K → Prop} {V : PointSpace Λ K} {T T' : IdealSheaf Λ K}
    {r₀ : ℕ} (h : WindowHypotheses (p := p) F eqv V T r₀) (he : ∀ R ∈ V, T R = T' R) : WindowHypotheses (p := p) F eqv V T' r₀ := by
  obtain ⟨h1, h2, h3, h4, h5, ⟨m1, m2, m3⟩, h7, h8⟩ := h
  refine ⟨h1, h2, h3, h4, h5, ⟨?_, ?_, fun R hR => ?_⟩, fun R hR t ht => h7 R hR t ((he R hR).trans ht), h8⟩
  · intro A hA hAV
    obtain ⟨S, s1, s2, s3, s4⟩ := m1 A hA hAV
    exact ⟨S, s1, s2, s3, fun R hR => (he R (hAV hR)).symm.trans (s4 R hR)⟩
  · intro A hA hAi hAV
    obtain ⟨S, s1, s2, s4⟩ := m2 A hA hAi hAV
    exact ⟨S, s1, s2, fun R hR => (he R (hAV hR)).symm.trans (s4 R hR)⟩
  · obtain ⟨m, hm, hmR⟩ := m3 R hR
    exact ⟨m, hm, (he R hR).symm.trans hmR⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TowerLeafDescent.isPrincipalAt_boundaryIdeal [FaithfulSMul Λ K] (hB : ChartAxioms Λ) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K} {K' : Type u} [Field K'] [Algebra Λ K'] [Algebra K K']
    [IsScalarTower Λ K K'] {l : ℕ} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase B.F l K') : ∀ R ∈ X'.F.X, IsPrincipalAt X'.F.π R :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.isPrincipalAt_boundaryIdeal_frameOverBase hB (fun R hR => (B.snc R hR).2) X'

end

section
variable {Λ K K₂ : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K₂] [Algebra Λ K₂] [Algebra K K₂]
  [IsScalarTower Λ K K₂]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TowerLeafDescent.exists_dominates_of_isUnitRadiusQuotient {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} {T : K₂} {r₀ : ℕ} {W : PointSpace Λ K₂} (hU : IsUnitRadiusQuotient F T r₀ W)
    {R : Subalgebra Λ K₂} (hR : R ∈ W) : ∃ R₁ ∈ F.X, Dominates (comapBase (K := K) R) R₁ := by
  by_contra hne
  push Not at hne
  obtain ⟨f, hf, hu⟩ := hU R hR
  have h0 : pullToExtension F.X F.π R = spanIn R ∅ := by
    unfold pullToExtension
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    rintro y ⟨R₁, hR₁, hd, -⟩ -
    exact hne R₁ hR₁ hd
  rw [h0] at hf
  have hfm : algebraMap K K₂ f ∈ spanIn R ∅ := by rw [hf]; exact Submodule.subset_span rfl
  have hf0 : algebraMap K K₂ f = 0 := by
    unfold spanIn at hfm
    simpa using hfm
  have : f = 0 := (algebraMap K K₂).injective (by rw [hf0, map_zero])
  rw [this, map_zero, div_zero] at hu
  exact hu.2.1 rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TowerLeafDescent
