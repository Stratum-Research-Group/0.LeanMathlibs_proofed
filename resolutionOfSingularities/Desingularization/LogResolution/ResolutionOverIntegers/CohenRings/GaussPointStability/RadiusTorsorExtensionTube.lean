import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RadiusTorsorQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.CubeExtension
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.RadiusTorsorChartDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdealProductAdmissibility
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.RadiusTorsorFrame
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorCover
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorChartGrading
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CoherentIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorLiftTube
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorLiftTube end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorLiftTube
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RadiusTorsorLifts
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorLiftTube
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [FaithfulSMul k K'] [Field K'']
  [Algebra k K''] [FaithfulSMul k K''] [Algebra K' K''] [IsScalarTower k K' K'']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {mtΛ : ℕ} {tΛ : Fin mtΛ → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RadiusTorsorLifts.extensionSubalgebra_mem_space_of_isBoundaryRadiusTorsor (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hgr : GradingProperties k) (hBaseIsModel : BaseIsModel k) (P : UntiltPoint V k K' tΛ) [IsDomain (UntiltRing V P.ξ)]
    (T : K'') (hT : Transcendental K' T) {t : UntiltField V P.ξ} (ht : t ≠ 0) {j : ℕ} {F : EquivariantBoundaryVariety k K' j}
    {F'' : EquivariantBoundaryVariety k K'' (j + 1)} {Dd : IdealSheaf k K'} {r : ℕ} (hr : 0 < r) (hRadiusTorsor : IsBoundaryRadiusTorsor F Dd r T F'')
    (hPX : P.R ∈ F.X) (h1 : (1 : K') ∈ F.π P.R) : extensionSubalgebra P T hT t ∈ F''.X := by
  obtain ⟨hD1, ⟨t1, t2, t3, t4, t5, t6⟩, hTO⟩ := hRadiusTorsor
  have hH : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorHypotheses F F.X F.X F.π Dd r :=
    ⟨hBaseIsModel K' j F, FrameOverBase.isOpenSubspace_self F.var, FrameOverBase.nonempty_of_isNormalVariety F.var, F.inv, hr, t1, t2, t3, t4, t5, t6⟩
  obtain ⟨A, m₁, m₂, hTorsorChart, hPA⟩ := RadiusTorsor.radiusTorsorChartsCover_of_gradingProperties hB hgr K' j F F.X F.X F.π Dd r hH P.R hPX
  have hTD1 := isRadiusTorsorChartData_one hTorsorChart hD1
  have hAR : A ≤ P.R := (hB.spec_iff.1 hPA).2.1
  have hm₁A : m₁ ∈ A := hTorsorChart.2.2.2.1
  have h1' : (1 : K') ∈ Submodule.span P.R {m₁} := by
    have := h1; rw [(hTorsorChart.2.2.2.2.2.2.2 P.R hPA).1] at this; exact this
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h1'
  have ha' : (a : K') * m₁ = 1 := by rw [← smul_eq_mul, ← Subalgebra.smul_def]; exact ha
  have hm₁0 : m₁ ≠ 0 := by intro h; rw [h, mul_zero] at ha'; exact zero_ne_one ha'
  have hinv : 1 / m₁ ∈ P.R := by
    rw [one_div, inv_eq_of_mul_eq_one_left ha']; exact a.2
  have hTu := isUnitIn_liftSupport_of_ne_zero P T hT ht
  have hu : radiusTorsorUnit m₁ 1 r T ∈ extensionSubalgebra P T hT t :=
    (extensionSubalgebra P T hT t).mul_mem (algebraMap_mem_extensionSubalgebra P T hT t hinv) ((extensionSubalgebra P T hT t).pow_mem (element_mem_extensionSubalgebra P T hT t) r)
  have hui : (radiusTorsorUnit m₁ 1 r T)⁻¹ ∈ extensionSubalgebra P T hT t := by
    have e : (radiusTorsorUnit m₁ 1 r T)⁻¹ = algebraMap K' K'' m₁ * (T⁻¹) ^ r := by
      unfold radiusTorsorUnit; rw [mul_inv, ← map_inv₀, one_div, inv_inv, inv_pow]
    rw [e]
    exact (extensionSubalgebra P T hT t).mul_mem (algebraMap_mem_extensionSubalgebra P T hT t (hAR hm₁A)) ((extensionSubalgebra P T hT t).pow_mem hTu.2.2 r)
  have hadj : IntermediateField.adjoin K' {T} = ⊤ := hTO.2.1
  have hRs := liftSupport_mem_spec_adjoin hB P T hT t hPA
  have hN : ∀ x : K'', IsIntegral (extensionSubalgebra P T hT t) x → x ∈ extensionSubalgebra P T hT t :=
    (hB.pt ⟨adjoinElement A T, CubeVariety.isNormalAffineChart_adjoinElement hTorsorChart.1 hT hadj, hRs⟩).2.1
  have hle : radiusTorsorChart A m₁ 1 r T ≤ extensionSubalgebra P T hT t :=
    RadiusTorsorChart.radiusTorsorChart_le_of_isIntegrallyClosed hN (by rw [comapBase_extensionSubalgebra]; exact hAR) hu hui
  have hTc : T ∈ radiusTorsorChart A m₁ 1 r T := by
    rw [← RadiusTorsor.normalization_laurentAdjoinWithVariable hm₁0 one_ne_zero hr (by rw [div_one]; exact hm₁A)]
    exact RadiusTorsor.le_normalization _ (Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr rfl))))
  have hadjle : adjoinElement A T ≤ radiusTorsorChart A m₁ 1 r T :=
    ToricExtensionRegularity.adjoinElement_le (ToricExtensionNormalizedBlowup.mapToExtensionField_le_iff.1 (RadiusTorsor.mapToExtensionField_le_radiusTorsorChart A m₁ 1 r T)) hTc
  have hspec : extensionSubalgebra P T hT t ∈ spec (radiusTorsorChart A m₁ 1 r T) := by
    refine hB.spec_iff.2 ⟨isLocalSubalgebra_liftSupport P T hT t, hle, fun x hx => ?_⟩
    obtain ⟨a, ha, b, hb, hbu, hx⟩ := (hB.spec_iff.1 hRs).2.2 x hx
    exact ⟨a, hadjle ha, b, hadjle hb, hbu, hx⟩
  rw [hTO.2.2.1]
  exact ⟨A, m₁, 1, hTD1, hspec⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RadiusTorsorLifts
