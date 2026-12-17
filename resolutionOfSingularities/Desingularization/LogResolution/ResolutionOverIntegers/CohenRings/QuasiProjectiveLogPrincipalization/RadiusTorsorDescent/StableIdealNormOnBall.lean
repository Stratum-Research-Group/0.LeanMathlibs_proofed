import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.UntiltTubeChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BoundaryVarietyAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.WittVectorDVR
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.ResidueFieldCardinality
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.PowerSeriesExtension.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.SmallDefectInputs
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.CubeTower
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.PositivePart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CoherentIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ExtensionFields.ExtensionFieldTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricExtensionAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelLifting.MapToExtensionField
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.ExtensionFieldBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.AdmissibleIdealOfFunction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.DescendedChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelOverTower
namespace Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.QuasiProjectiveModels end Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.QuasiProjectiveModels

namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization


open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

section
variable {k K : Type u} [CommRing k] [IsDomain k] [IsLocalRing k] [IsNoetherianRing k] [CharZero k] [Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite k)] [Field K] [Algebra k K]
  [FaithfulSMul k K]
variable {mm : ℕ} {tt : Fin mm → k}
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {eb : ℕ} {sb : Fin eb → k} {φb : k →+* k}
variable (V : PerfectCompleteValuation p O) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F)
variable [Fact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters B.F tt)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.stableIdealNormConstantOnBall : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.StableIdealNormConstantOnBall V tt T := by
  have : FaithfulSMul k (T.Kf 0) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.RankZeroPieces.faithfulSMul_extension (K := K)
  have hb := T.base_bij
  intro J hJ P hP Q hQ
  obtain ⟨c, j, j', τ, τ', hPl, hQl, hIsNear, hd⟩ := hQ
  obtain ⟨Q₀, hQ₀, hQ₀l, hQ₀J⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.DescendedChart.exists_isChartLift_mem_untiltTube (T.X' 0).F c Q j' τ' hQl
  rw [← hQ₀J J hJ.1]
  have hch : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (comapBase (K := K) c.A) := by
    rw [← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.ExtensionFieldTransport.isNormalAffineChart_mapToExtensionField_iff hb, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.mapToExtensionField_comapBase hb.2]; exact c.chart
  have hup : ∀ R ∈ spec (comapBase (K := K) c.A), mapToExtensionField (K' := T.Kf 0) R ∈ spec c.A := by
    intro R hR
    have h1 := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.ExtensionFieldTransport.mem_spec_mapToExtensionField_iff hb (A := comapBase (K := K) c.A) (R' := mapToExtensionField (K' := T.Kf 0) R)).2
      (by rwa [Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.comapBase_mapToExtensionField])
    rwa [Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.mapToExtensionField_comapBase hb.2] at h1
  have hBX : ∀ R ∈ spec (comapBase (K := K) c.A), R ∈ B.F.X := by
    intro R hR
    have h1 := c.sub (hup R hR)
    rw [T.base_X] at h1
    obtain ⟨R2, hR2, e⟩ := h1
    have e2 := congrArg (comapBase (K := K)) e
    simp only [Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.comapBase_mapToExtensionField] at e2
    rwa [← e2]
  have hpi : ∀ R ∈ spec (comapBase (K := K) c.A), B.F.π R =
      spanIn R {(((∏ i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.DescendedChart.coordinateComapBase (K := K) hb c i ^ c.C.α i : comapBase (K := K) c.A)) : K)} := by
    have hx : (∏ i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.DescendedChart.coordinateComapBase (K := K) hb c i ^ c.C.α i : comapBase (K := K) c.A) =
        Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.ComapBaseChart.equivComapBase hb c.A (∏ i, c.xA i ^ c.C.α i) := by
      simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.DescendedChart.coordinateComapBase, map_prod, map_pow]
    rw [hx]
    intro R hR
    have h1 := c.pi _ (hup R hR)
    have h2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.pulledBoundaryIdeal (T.X' 0) (mapToExtensionField R) = algebraMap K (T.Kf 0) '' B.F.π R := by
      show pullback _ _ _ = _
      rw [(Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.idealSheafProperties k).pull_self (T.X' 0).F.var (T.X' 0).F.idl (c.sub (hup R hR)),
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.RankZeroPieces.boundaryIdeal_mapToExtensionField T (hBX R hR)]
    rw [h2, ← Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.ComapBaseChart.algebraMap_equivComapBase hb c.A (∏ i, c.xA i ^ c.C.α i), ← Set.image_singleton,
      Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.spanIn_mapToExtensionField_image] at h1
    exact (Set.image_injective.2 (algebraMap K (T.Kf 0)).injective) h1
  exact hJ.2.2.2 P hP.1 Q₀ ⟨hP.1, hQ₀, ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.DescendedChart.chartComapBase hb c B.F.π B.F.X hch hBX hpi, j, j', τ, τ',
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.DescendedChart.isChartLift_descendedChart hb c _ _ hch hBX hpi P j τ hPl,
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.DescendedChart.isChartLift_descendedChart hb c _ _ hch hBX hpi Q₀ j' τ' hQ₀l, hIsNear, hd⟩,
    fun i => i.elim0⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.smallDefectInputs : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.BaseIsStrictNormalCrossings T ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.StableIdealNormConstantOnBall V tt T ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.ExistsAdmissibleIdealOfFunction T :=
  ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.baseIsStrictNormalCrossings T, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.stableIdealNormConstantOnBall V T, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.existsAdmissibleIdealOfFunction T⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
