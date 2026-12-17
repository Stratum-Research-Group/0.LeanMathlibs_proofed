import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorQuasiProjective
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.TorsorCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.CenteredChartLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.UniformCokernelBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.CotangentCokernelBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.JacobianMinorLowerBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtensionInvariantCover
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.TowerSncStructureDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorBoundaryIdealCoherent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SliceSncGeneralization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.LiftsOffBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.LiftsNonempty
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.fiberPointImageMemDivisorSpace_of_sliceSnc (hA : ExistsTorsorPointOverLift Λ p κ red s t φ) (hS : SliceIsStrictNormalCrossings Λ p κ red s t φ) (hG : SliceSncGeneralization Λ p κ red s t φ) :
    FiberPointImageMemDivisorSpace Λ p κ red s t φ := by
  intro hb
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.HasBaseDatum.of_frobeniusLiftBase hb
  haveI := hb.isDomain
  haveI := hb.isNoetherianRing_of_frobeniusLiftBase
  haveI := hb.charZero
  intro D P
  have hM : ModelProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.modelProperties Λ
  have hmod : D.Hp.F.IsBlowupModel D.blowupSpace := hM.isModel_blowup (hM.self D.Hp.F).1 D.q
  obtain ⟨hξV, hξoff⟩ := ((hM.var hmod).2.2.2.2.2 P.ξ).mpr ⟨P.ξmem, P.ξoff⟩
  have h1 : (1 : P.K') ∈ P.boundaryIdeal P.fiberPointImage := by
    apply Submodule.subset_span
    exact ⟨1, P.ξ, hξV, P.ξη, hξoff, fun y hy => ⟨y, hy, rfl⟩, (map_one P.ρ).symm⟩
  refine ⟨⟨P.ξ, hξV, P.ξη, rfl, ?_⟩, h1⟩
  have hw₀ : D.S.w ∈ D.C' := D.nb.2.1
  obtain ⟨w', hw'⟩ := liftsNonempty Λ p κ red s t φ hb D.S D.XT (D.j + 1) D.S.w (D.nb.1 hw₀)
  obtain ⟨wHp, hR, hover, hcen, hTv, w'', hw'', wH, hwH, hover', hres⟩ := hA hb D P D.S.w hw₀ w' hw'
  have hord := D.ord D.S.w hw₀ w'' hw'' wH hwH hover' wHp hR hres hTv
  have hoff := lifts_off_boundary Λ p κ red s φ hb D P D.S.w hw₀ w' hw' wHp hR hover
  have htube : wHp ∈ D.Hp.F.tube D.Hp.F.X := ⟨hR, hoff, hcen⟩
  obtain ⟨x, ⟨hxV, hxc⟩, -⟩ := hM.centre hmod htube
  have hxξ : x ≤ P.ξ := hxc.1.trans hover.1
  have hxη : x ≤ P.η := hxξ.trans P.ξη
  obtain ⟨m, f', hm, hf', hfI, hL, -⟩ := hord x hxV hxc
  have hsx := hS hb D P x hxV hxη m f' hm hf' hfI hL
  exact hG hb D P x hxV P.ξ hξV hxξ P.ξη hξoff hsx

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
