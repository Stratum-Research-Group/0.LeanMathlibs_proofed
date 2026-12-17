import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.CenteredChartLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtensionInvariantCover
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.TowerSncStructureDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UniformLiftToRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.AlgEquivLift
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ChartAlgEquiv end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ChartAlgEquiv
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.liftsNonempty (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) : LiftsNonempty Λ p κ red s t φ := by
  intro hB S XT j w₀ hw
  have hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.GaussExtensionCover.ExistsGaussExtensionInvariantCover Λ p κ red s t φ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorExistence.exists_gaussExtension_to_radiusTorsor
  obtain ⟨⟨hR₀, h1₀, -⟩, hnorm⟩ := hw
  have hc : 0 < idealNorm S.F.X S.F.π w₀ := by
    rw [hnorm]
    exact Real.exp_pos _
  have hr : 0 < S.radiusExponent := by
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.radiusExponent
    omega
  induction j with
  | zero =>
    have hnbl : w₀.R ∈ normalizedBlowup S.F.X S.F.π :=
      (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties.mem_normalizedBlowup_iff_isPrincipalAt (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB)
        S.F.var S.F.idl hR₀).2 (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ChartAlgEquiv.isPrincipalAt_boundaryIdeal_of_one_mem S.F hR₀ h1₀)
    refine ⟨Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ChartAlgEquiv.mapOfAlgEquiv XT.base w₀, ?_, rfl, fun f => ?_⟩
    · exact (XT.pts0 _).2 (by
        rw [show (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ChartAlgEquiv.mapOfAlgEquiv XT.base w₀).R = w₀.R.map XT.base.toAlgHom from rfl,
          Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ChartAlgEquiv.comap_map_algEquiv]
        exact hnbl)
    · show w₀.v (XT.base.symm (XT.base f)) = w₀.v f
      rw [AlgEquiv.symm_apply_apply]
  | succ i ih =>
    obtain ⟨w, hw⟩ := ih
    have hwR := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DescentLevels.point_mem_space_of_mem_lifts XT i hw
    have h1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DescentLevels.one_mem_boundaryIdeal_of_mem_lifts XT hR₀ h1₀ i hw
    obtain ⟨wp, hRp, hres, hT⟩ := hE hB (XT.KT i) (XT.KT (i + 1)) i (XT.FX i) (XT.FX i).X (XT.FX i).π unitIdeal S.radiusExponent
      (XT.T i) (XT.FX (i + 1)) hr (XT.FX i).inv (XT.hyp i) (XT.isRadiusTorsorFrame i) w hwR h1 _ hc
    exact ⟨wp, hRp, w, hw, hres, hT⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
