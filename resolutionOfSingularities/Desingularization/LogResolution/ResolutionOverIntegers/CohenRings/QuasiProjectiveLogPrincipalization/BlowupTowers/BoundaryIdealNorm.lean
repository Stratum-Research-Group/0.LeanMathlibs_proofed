import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.StablePullbackToRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorConstancy
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LogBlowupTower
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.PullToExtensionAdmissibility
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.BaseRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorsorCharts
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.GermBaseConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CubeTowerBoundaryIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.DominatingIdealsOnTower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.GermAxiomRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.MonomialAtBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BaseGeometryOfTower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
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


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u

namespace PullToExtensionStability
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution 
open Classical

section
variable {k : Type u} [CommRing k] [HasBoundaryVarietyAxioms k]
variable {K K₂ : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] [Field K₂] [Algebra k K₂] [FaithfulSMul k K₂]
  [Algebra K K₂] [IsScalarTower k K K₂]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {nb : ℕ} {tb : Fin nb → k}
variable {j : ℕ} {F : EquivariantBoundaryVariety k K j} {F₂ : EquivariantBoundaryVariety k K₂ (j + 1)} {T : K₂} {r₀ : ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PullToExtensionStability.comapBase_mem_space (hRadiusTorsor : IsRadiusTorsorVariable F F₂ T r₀) (hr : 0 < r₀) (hPr : ∀ R ∈ F.X, IsPrincipalAt F.π R)
    {R' : Subalgebra k K₂} (hR' : R' ∈ F₂.X) : comapBase (K := K) R' ∈ F.X := by
  have hX := hRadiusTorsor.2.2.1
  rw [hX] at hR'
  obtain ⟨A, m₁, m₂, hD, hRs⟩ := hR'
  have hH := TorsorChart.torsorHypotheses_space (HasBoundaryVarietyAxioms.var (k := k)) (HasBoundaryVarietyAxioms.model (k := k)) (HasBoundaryVarietyAxioms.idls (k := k)) F hr hPr
  exact hD.2.2.1 (TorsorChart.comapBase_mem_spec_of_mem_spec_torsorChart (HasBoundaryVarietyAxioms.base (k := k)) (HasBoundaryVarietyAxioms.krull (k := k)) hH hRadiusTorsor.1 hRadiusTorsor.2.1 hD hRs)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PullToExtensionStability.untiltIdealNorm_congr {K' : Type u} [Field K'] [Algebra k K'] {W : PointSpace k K'} {J J' : IdealSheaf k K'}
    (h : ∀ R ∈ W, J R = J' R) (P : UntiltPoint V k K' tb) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W J P = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W J' P := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm
  congr 1
  ext x
  constructor
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨R, hR, hc, f, by rw [← h R hR]; exact hf, rfl⟩
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨R, hR, hc, f, by rw [h R hR]; exact hf, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PullToExtensionStability.untiltIdealNorm_pullToExtension_eq_restrict (hCy : UntiltFieldIsValued V) (hRadiusTorsor : IsRadiusTorsorVariable F F₂ T r₀) (hr : 0 < r₀) (hPr : ∀ R ∈ F.X, IsPrincipalAt F.π R)
    {J : IdealSheaf k K} (hJ : IsCoherentIdeal F.X J) (P : UntiltPoint V k K₂ tb) (hc : ∃ R' ∈ F₂.X, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R') :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F₂.X (pullToExtension F.X J) P = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X J (MonomialNormOnUnitBall.restrict (K := K) P) := by
  obtain ⟨R', hR', hcR'⟩ := hc
  have hJsub : ∀ R ∈ F.X, J R ⊆ R := fun R hR =>
    ((HasBoundaryVarietyAxioms.idls (k := k)).at_pt ⟨subset_rfl, fun _ hR => (HasBoundaryVarietyAxioms.var (k := k)).pt F.var hR⟩ hJ hR).1
  exact MonomialNormOnUnitBall.untiltIdealNorm_pullToExtension hCy (SeparatedCenters.isSeparated_of_subset_isNormalVariety F.var subset_rfl) hJsub P hR' hcR'
    (comapBase_mem_space hRadiusTorsor hr hPr hR') ⟨le_rfl, subset_rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PullToExtensionStability.boundaryIdeal_eq_pullToExtension (hRadiusTorsor : IsRadiusTorsorVariable F F₂ T r₀) : ∀ R' ∈ F₂.X, F₂.π R' = pullToExtension F.X F.π R' := by
    intro R' hR'
    rw [hRadiusTorsor.2.2.2.1 R' hR']
    unfold pullToExtension
    congr 2
    ext f
    constructor
    · rintro ⟨R, hR, hd, hf⟩
      exact ⟨R, hR, hd, by rw [← (HasBoundaryVarietyAxioms.idls (k := k)).pull_self F.var F.idl hR]; exact hf⟩
    · rintro ⟨R, hR, hd, hf⟩
      exact ⟨R, hR, hd, by rw [(HasBoundaryVarietyAxioms.idls (k := k)).pull_self F.var F.idl hR]; exact hf⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PullToExtensionStability.untiltIdealNorm_boundaryIdeal_eq_restrict (hCy : UntiltFieldIsValued V) (hRadiusTorsor : IsRadiusTorsorVariable F F₂ T r₀) (hr : 0 < r₀) (hPr : ∀ R ∈ F.X, IsPrincipalAt F.π R)
    (P : UntiltPoint V k K₂ tb) (hc : ∃ R' ∈ F₂.X, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R') :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F₂.X F₂.π P = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π (MonomialNormOnUnitBall.restrict (K := K) P) := by
  rw [untiltIdealNorm_congr (boundaryIdeal_eq_pullToExtension hRadiusTorsor) P, untiltIdealNorm_pullToExtension_eq_restrict hCy hRadiusTorsor hr hPr F.idl P hc]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PullToExtensionStability.one_mem_boundaryIdeal_comapBase (hRadiusTorsor : IsRadiusTorsorVariable F F₂ T r₀) (hr : 0 < r₀) (hPr : ∀ R ∈ F.X, IsPrincipalAt F.π R)
    {R' : Subalgebra k K₂} (hR' : R' ∈ F₂.X) (h1 : (1 : K₂) ∈ F₂.π R') : (1 : K) ∈ F.π (comapBase (K := K) R') := by
  have hR₀ := comapBase_mem_space hRadiusTorsor hr hPr hR'
  obtain ⟨B₁, -, hB₁, -⟩ := (HasBoundaryVarietyAxioms.var (k := k)).pt F₂.var hR'
  have hloc : IsLocalSubalgebra (comapBase (K := K) R') := TorusFrameDescent.isLocalSubalgebra_comapBase (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.isLocalSubalgebra_of_mem_spec (HasBoundaryVarietyAxioms.base (k := k)) hB₁)
  obtain ⟨g, hg⟩ := hPr _ hR₀
  rw [boundaryIdeal_eq_pullToExtension hRadiusTorsor R' hR'] at h1
  have hsub : {f | ∃ R ∈ F.X, Dominates (comapBase (K := K) R') R ∧ f ∈ F.π R} ⊆ F.π (comapBase (K := K) R') := by
    rintro f ⟨R, hR, hd, hf⟩
    rw [(HasBoundaryVarietyAxioms.var (k := k)).dom_eq F.var hR hR₀ hloc hd ⟨le_rfl, subset_rfl⟩] at hf
    exact hf
  have h2 : (1 : K₂) ∈ spanIn R' ((algebraMap K K₂) '' spanIn (comapBase (K := K) R') {g}) := by
    rw [← hg]
    exact Submodule.span_mono (Set.image_mono hsub) h1
  rw [TorusFrameDescent.spanIn_image_spanIn R' le_rfl, Set.image_singleton] at h2
  obtain ⟨r, hr1⟩ := SeparatedCenters.mem_spanIn_singleton.1 h2
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [map_zero, mul_zero] at hr1
    exact zero_ne_one hr1
  have hgi : g⁻¹ ∈ comapBase (K := K) R' := by
    show algebraMap K K₂ g⁻¹ ∈ R'
    rw [map_inv₀, ← eq_inv_of_mul_eq_one_left hr1]
    exact r.2
  rw [hg]
  exact SeparatedCenters.mem_spanIn_singleton.2 ⟨⟨g⁻¹, hgi⟩, inv_mul_cancel₀ hg0⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PullToExtensionStability.restrict_mem_untiltTube (hCy : UntiltFieldIsValued V) (hRadiusTorsor : IsRadiusTorsorVariable F F₂ T r₀) (hr : 0 < r₀) (hPr : ∀ R ∈ F.X, IsPrincipalAt F.π R)
    (P : UntiltPoint V k K₂ tb) (hP : P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube (V := V) (t := tb) F₂ F₂.X) :
    MonomialNormOnUnitBall.restrict (K := K) P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube (V := V) (t := tb) F F.X := by
  obtain ⟨hPR, h1, ⟨R', hR', hc⟩, hlt⟩ := hP
  refine ⟨comapBase_mem_space hRadiusTorsor hr hPr hPR, one_mem_boundaryIdeal_comapBase hRadiusTorsor hr hPr hPR h1,
    ⟨comapBase (K := K) R', comapBase_mem_space hRadiusTorsor hr hPr hR', MonomialNormOnUnitBall.isCenter_restrict_comapBase hc⟩, ?_⟩
  rw [← untiltIdealNorm_boundaryIdeal_eq_restrict hCy hRadiusTorsor hr hPr P ⟨R', hR', hc⟩]
  exact hlt

end
end PullToExtensionStability
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
