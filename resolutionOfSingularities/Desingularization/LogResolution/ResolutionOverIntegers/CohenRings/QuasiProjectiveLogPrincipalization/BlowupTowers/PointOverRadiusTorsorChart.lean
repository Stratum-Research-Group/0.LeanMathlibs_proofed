import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ToricAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.JacobianBound
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.RadiusTorsorOpen
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorsorCharts
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.RadiusTorsorChartComapBase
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

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorChartPoints.exists_radiusTorsorChart_point_over (hb : ChartAxioms Λ) (hv : VarietyProperties Λ) (hm : ModelProperties Λ) (hk : KrullDomainProperty Λ) (hI : IdealSheafProperties Λ) (hN : NormalizedBlowupProperties Λ)
    {K K₂ : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K₂] [Algebra Λ K₂] [FaithfulSMul Λ K₂]
    [Algebra K K₂] [IsScalarTower Λ K K₂] {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} {F₂ : EquivariantBoundaryVariety Λ K₂ (j + 1)}
    {V : PointSpace Λ K} {T : K₂} {r₀ : ℕ} {mm : IdealSheaf Λ K₂}
    (hDom : StablePrincipalization.IsSncDomain F (fun _ => True) V) (hPr : ∀ R ∈ F.X, IsPrincipalAt F.π R) (hr : 0 < r₀)
    (hRad : StablePrincipalization.IsRadiusTorsorVariable F F₂ T r₀) {z : Subalgebra Λ K} (hz : z ∈ V)
    {R' : Subalgebra Λ K₂} (hR' : R' ∈ normalizedBlowup (StablePrincipalization.radiusTorsor F V r₀ T) mm) {W' : Subalgebra Λ K₂}
    (hW'v : ∀ x : K₂, x ∈ W' ∨ x⁻¹ ∈ W') (hW'R' : Dominates W' R')
    (hW'z : Dominates (W'.comap (IsScalarTower.toAlgHom Λ K K₂)) z) :
    ∃ (R₀ : Subalgebra Λ K₂) (A : Subalgebra Λ K) (m₁ m₂ : K), Dominates R' R₀ ∧
      IsRadiusTorsorChartData F.G V (frameBoundaryIdeal F) unitIdeal A m₁ m₂ ∧ R₀ ∈ spec (radiusTorsorChart A m₁ m₂ r₀ T) ∧ comapBase (K := K) R₀ = z := by
  obtain ⟨⟨W, ⟨J, hJ, rfl⟩, hVo⟩, hVne, -, hVinv, -⟩ := hDom
  obtain ⟨hTt, hTK, -⟩ := hRad
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hdom⟩ := hR'
  obtain ⟨A, m₁, m₂, hD, hR₀s⟩ := hR₀
  have hH := TorsorChart.torsorHypotheses_of_isOpenSubspace_normalizedBlowup hb hv hm hI hN F hJ hPr hVo hVne hVinv hr
  have hRA := TorsorChart.comapBase_mem_spec_of_mem_spec_torsorChart hb hk hH hTt hTK hD hR₀s
  have hWvar := (hm.var (hm.isModel_blowup (hm.self F).1 hJ)).1
  have hVvar : IsNormalVariety V := hv.openVar K V _ hWvar hVo hVne
  have hd1 : Dominates (comapBase (K := K) W') (comapBase (K := K) R₀) := TorsorChart.dominates_comapBase (dominates_trans hW'R' hdom)
  have hloc : IsLocalSubalgebra (comapBase (K := K) W') := (hb.val (isValuationSubalgebra_comapBase hW'v)).1
  have heq := hv.dom_eq hVvar (hD.2.2.1 hRA) hz hloc hd1 hW'z
  exact ⟨R₀, A, m₁, m₂, hdom, hD, hR₀s, heq⟩

end RadiusTorsorChartPoints
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
