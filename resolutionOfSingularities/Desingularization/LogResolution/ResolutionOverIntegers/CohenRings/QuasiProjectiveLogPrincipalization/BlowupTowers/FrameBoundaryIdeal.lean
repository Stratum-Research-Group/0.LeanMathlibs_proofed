import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.PointOverRadiusTorsorChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.RadiusTorsorChartBoundaryIdeal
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
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorChartPoint end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorChartPoint

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u

namespace RadiusTorsorChartPoints
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorChartPoint

variable {Λ : Type u} [CommRing Λ] [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorChartPoints.frameBoundaryIdeal_eq_span_of_mem_normalizedBlowup (hb : ChartAxioms Λ) (hgr : GradingProperties Λ) (hv : VarietyProperties Λ) (hm : ModelProperties Λ) (hk : KrullDomainProperty Λ) (hnf : NormalizationFinite Λ)
    (hI : IdealSheafProperties Λ) (hN : NormalizedBlowupProperties Λ)
    {K K₂ : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K₂] [Algebra Λ K₂] [FaithfulSMul Λ K₂]
    [Algebra K K₂] [IsScalarTower Λ K K₂] {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} {F₂ : EquivariantBoundaryVariety Λ K₂ (j + 1)}
    {V : PointSpace Λ K} {T : K₂} {r₀ : ℕ} {mm : IdealSheaf Λ K₂}
    (hDom : StablePrincipalization.IsSncDomain F (fun _ => True) V) (hPr : ∀ R ∈ F.X, IsPrincipalAt F.π R) (hr : 0 < r₀)
    (hRad : StablePrincipalization.IsRadiusTorsorVariable F F₂ T r₀) {R : Subalgebra Λ K₂} (hR : R ∈ normalizedBlowup (StablePrincipalization.radiusTorsor F V r₀ T) mm) (hloc : IsLocalSubalgebra R) :
    ∃ (R₂ : Subalgebra Λ K₂) (A₀ : Subalgebra Λ K) (n₁ n₂ : K), IsRadiusTorsorChartData F.G F.X F.π unitIdeal A₀ n₁ n₂ ∧
      R₂ ∈ spec (radiusTorsorChart A₀ n₁ n₂ r₀ T) ∧ Dominates R R₂ ∧ comapBase (K := K) R₂ ∈ spec A₀ ∧
      frameBoundaryIdeal F₂ R = spanIn R {algebraMap K K₂ n₁} := by
  obtain ⟨⟨W, ⟨J, hJ, rfl⟩, hVo⟩, -, -, hVinv, -⟩ := hDom
  obtain ⟨heq, -⟩ := torsorOpenInPulledModel hb hgr hv hm hk hnf hI hN F F₂ V J r₀ T hJ hVo hVinv hPr hr hRad
  obtain ⟨hTt, hTK, hX₂, hπ₂, -⟩ := id hRad
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hdom⟩ := hR
  rw [heq] at hR₀
  obtain ⟨⟨R₂, hR₂X, -, -, -, -, -, -, hdom2⟩, -⟩ := hR₀
  have hR₂X' := hR₂X
  rw [hX₂] at hR₂X'
  obtain ⟨A₀, n₁, n₂, hD, hR₂s⟩ := hR₂X'
  have hHX := TorsorChart.torsorHypotheses_space hv hm hI F hr hPr
  have hRA := TorsorChart.comapBase_mem_spec_of_mem_spec_torsorChart hb hk hHX hTt hTK hD hR₂s
  have hG : IsGeneratedOn A₀ (pullback F.X F.π) {n₁} := ⟨Set.singleton_subset_iff.2 hD.2.2.2.1, fun R hR => by
    rw [hI.pull_self F.var F.idl (hD.2.2.1 hR)]; exact (hD.2.2.2.2.2.2.2 R hR).1⟩
  have hπR₂ : F₂.π R₂ = spanIn R₂ {algebraMap K K₂ n₁} := by
    rw [hπ₂ R₂ hR₂X, (TorsorChart.genOn_torsorChart_pullToExtension hb hv hk hHX hTt hTK hD hG).2 R₂ hR₂s, Set.image_singleton]
  have hdRR₂ := dominates_trans hdom hdom2
  refine ⟨R₂, A₀, n₁, n₂, hD, hR₂s, hdRR₂, hRA, ?_⟩
  show pullback F₂.X F₂.π R = _
  rw [hI.pull_at F₂.var hR₂X hloc hdRR₂, hπR₂, spanIn_spanIn_of_le hdRR₂.1]

end RadiusTorsorChartPoints
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
