import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.InvertibleBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BoundaryVarietyAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.WittVectorDVR
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.ResidueFieldCardinality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GaussPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianBoundInputs
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelOverTower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizedBlowupCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.GaussPointCenteredCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricExtensionAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.CenterAndIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableBlowupWindow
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

namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.GaussPoint end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.GaussPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.UntiltCenterComparison end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.UntiltCenterComparison

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization


open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

section
variable {k K : Type u} [CommRing k] [IsLocalRing k] [Field K] [Algebra k K]
variable {mm : ℕ} {tt : Fin mm → k}
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {eb : ℕ} {sb : Fin eb → k} {φb : k →+* k}
variable (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F)
variable [Fact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters B.F tt)]

namespace GaussPoint


open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.GaussPoint Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.UntiltCenterComparison

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.GaussPoint.gaussPoint_point_eq_top {i : ℕ} {u : LocalSeminorm k (T.Kf i)} (h : ∃ g, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsGaussPoint V tt B.N (T.X' i) u g) :
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.gaussPoint V tt B.N (T.X' i) u).R = ⊤ := by
  simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.gaussPoint, dif_pos h]; exact h.choose_spec.1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.GaussPoint.exists_chart_gaussPoint_isCentredAt_generalization (hloc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red sb tt φb) (hGaussPointExistsUnique : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistsUnique k) (hGaussPointPreservesMonomialNorms : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointPreservesMonomialNorms k) (hPt : ValuativePointProperties k)
    (hV : VarietyProperties k) (hM : ModelProperties k) (i : ℕ) [FaithfulSMul k K] [FaithfulSMul k (T.Kf (i+1))]
    (hAC : MonicPolynomialsHaveRoots V) (hCy : UntiltFieldIsValued V) (hRC : Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.ChartLifts.IsLargeResidueField k V) (hp : B.F.p = p)
    (hBE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TubeCoveredByUntiltPoints V tt (T.X' (i+1)).F)
    {V' : PointSpace k (T.Kf (i+1))} (hV'D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+1)) V')
    {P : UntiltPoint V k (T.Kf (i+1)) tt} (hP : P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.boundaryPoints (Vp := V) (t := tt) (T.X' (i+1)).F V')
    {u : LocalSeminorm k (T.Kf (i+1))} (hu : u ∈ (T.X' (i+1)).F.normSphere) (hPu : P.LiesOver u) :
    ∃ (W : PointSpace k (T.Kf (i+1))) (R R₁ A : Subalgebra k (T.Kf (i+1))), IsNormalVariety W ∧ V' ⊆ W ∧ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ V' ∧ R₁ ∈ spec A ∧ R ≤ R₁ ∧
      u.IsCentredAt R ∧ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.gaussPoint V tt B.N (T.X' (i+1)) u).IsCentredAt R₁ ∧
      (∀ m ∈ boundaryMonoid (pullback (T.X' (i+1)).F.X (T.X' (i+1)).F.π) R, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.gaussPoint V tt B.N (T.X' (i+1)) u).v m = u.v m) ∧
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.gaussPoint V tt B.N (T.X' (i+1)) u ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube (T.X' (i+1)).F (T.X' (i+1)).F.X := by
  have hz : u ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube (T.X' (i+1)).F (T.X' (i+1)).F.X :=
    ⟨hu.1, by rw [hu.2]; exact Real.exp_lt_one_iff.2 (by norm_num)⟩
  have hBOK : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase B.F (some B.N) := ⟨B.N_pos, B.snc⟩
  obtain ⟨hex, -, -, hgz⟩ :=
    hGaussPointExistsUnique K (T.Kf (i+1)) p O V κ red _ _ sb tt φb hloc hAC hCy hRC.2 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.invertibleBoundaryVarietyOfSncBase B hp) B.N (i+1) (T.X' (i+1)) hBOK hBE u hz
  have hgR := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.GaussPoint.gaussPoint_point_eq_top V T hex
  obtain ⟨⟨hPX, hP1, ⟨R, hRV', hRc⟩, hPlt⟩, -⟩ := hP
  have hRcu : u.IsCentredAt R := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.UntiltCenterComparison.isCenter_iff_isCenteredAt hPu).1 hRc
  have huz' : u ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube (T.X' (i+1)).F V' := by
    refine ⟨⟨?_, ?_, R, hRV', hRcu⟩, ?_⟩
    · rw [hPu.1]; exact hPX
    · rw [hPu.1]; exact hP1
    · rw [← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.UntiltCenterComparison.untiltIdealNorm_eq_idealNorm hPu]; exact hPlt
  obtain ⟨⟨W, hW, hV'W⟩, -, -, hinv, heqv⟩ := hV'D
  have h4 := hGaussPointPreservesMonomialNorms K (T.Kf (i+1)) p O V κ red _ _ sb tt φb hloc hAC hCy hRC.2 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.invertibleBoundaryVarietyOfSncBase B hp) B.N (i+1) (T.X' (i+1)) hBOK hBE W V' hW hV'W
    hinv heqv u huz' R hRV' hRcu
  have hWv : IsNormalVariety W := (hM.var hW).1
  obtain ⟨R₁, hR₁R, hc₁⟩ := hPt.cen_ex (w := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.gaussPoint V tt B.N (T.X' (i+1)) u) (A := R) (by rw [hgR]; exact le_top) h4.1
  obtain ⟨hR₁W, hRR₁⟩ := (hV.gen hWv (hV'W.1 hRV')).1 hR₁R
  obtain ⟨A, hA, hRA, hAV'⟩ := hV'W.2 R hRV'
  have hR₁A : R₁ ∈ spec A :=
    hV.chart_mem hWv (hAV'.trans hV'W.1) hR₁W ((NormalizedBlowupProperties.le_of_mem_spec hRA).trans hRR₁)
  exact ⟨W, R, R₁, A, hWv, hV'W.1, hA, hRA, hAV', hR₁A, hRR₁, hRcu, hc₁, h4.2.1, hgz⟩

end GaussPoint

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.GaussPoint Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.GaussPoint Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.UntiltCenterComparison Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.GaussPoint Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.UntiltCenterComparison in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.gaussPointCentred_of_gaussPointExistsUnique (hloc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red sb tt φb) (hGaussPointExistsUnique : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistsUnique k) (hGaussPointPreservesMonomialNorms : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointPreservesMonomialNorms k) (hPt : ValuativePointProperties k)
    (hV : VarietyProperties k) (hM : ModelProperties k) (i : ℕ) [FaithfulSMul k K] [FaithfulSMul k (T.Kf (i+1))]
    (hAC : MonicPolynomialsHaveRoots V) (hCy : UntiltFieldIsValued V) (hRC : Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.ChartLifts.IsLargeResidueField k V) (hp : B.F.p = p)
    (hBE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TubeCoveredByUntiltPoints V tt (T.X' (i+1)).F) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.ExistsBoundaryPointOverGaussPoint V tt T i := by
  intro V' hV'D P hP u hu hPu
  obtain ⟨W, R, R₁, A, hWv, hV'W, -, -, hAV', hR₁A, -, -, hc₁, -, hgz⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.GaussPoint.exists_chart_gaussPoint_isCentredAt_generalization V T hloc hGaussPointExistsUnique hGaussPointPreservesMonomialNorms hPt hV hM i hAC hCy hRC hp hBE hV'D hP hu hPu
  obtain ⟨P₁, hP₁⟩ := hBE _ hgz
  refine ⟨P₁, ⟨⟨?_, ?_, ⟨R₁, hAV' hR₁A, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.UntiltCenterComparison.isCenter_iff_isCenteredAt hP₁).2 hc₁⟩, ?_⟩, ?_⟩, hP₁⟩
  · rw [← hP₁.1]; exact hgz.1.1
  · rw [← hP₁.1]; exact hgz.1.2.1
  · rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.UntiltCenterComparison.untiltIdealNorm_eq_idealNorm hP₁]; exact hgz.2
  · rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.UntiltCenterComparison.untiltIdealNorm_eq_idealNorm hP₁]; exact hgz.2

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.GaussPoint Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.GaussPoint Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.UntiltCenterComparison Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.GaussPoint Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.UntiltCenterComparison in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.monomialNormsPreserved_of_gaussPointExistsUnique (hloc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red sb tt φb) (hGaussPointExistsUnique : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistsUnique k) (hGaussPointPreservesMonomialNorms : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointPreservesMonomialNorms k) (hPt : ValuativePointProperties k)
    (hV : VarietyProperties k) (hM : ModelProperties k) (i : ℕ) [FaithfulSMul k K] [FaithfulSMul k (T.Kf (i+1))]
    (hAC : MonicPolynomialsHaveRoots V) (hCy : UntiltFieldIsValued V) (hRC : Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.ChartLifts.IsLargeResidueField k V) (hp : B.F.p = p)
    (hBE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TubeCoveredByUntiltPoints V tt (T.X' (i+1)).F) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.InvertibleMonomialNormEqAtGaussPoint V tt T i := by
  intro V' Jc hV'D hJc u hu P P₁ hP _ hPu hP₁g
  obtain ⟨W, R, R₁, A, hWv, hV'W, hA, hRA, hAV', hR₁A, hRR₁, hRcu, hc₁, hmono, -⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.GaussPoint.exists_chart_gaussPoint_isCentredAt_generalization V T hloc hGaussPointExistsUnique hGaussPointPreservesMonomialNorms hPt hV hM i hAC hCy hRC hp hBE hV'D hP hu hPu
  obtain ⟨m, hm, hJm⟩ := hJc.2.2 R (hAV' hRA)
  obtain ⟨S, -, -, -, hJS⟩ := hJc.1 A hA hAV'
  have hRS : spanIn R S = spanIn R {m} := (hJS R hRA).symm.trans hJm
  have hJm₁ : Jc R₁ = spanIn R₁ {m} := by
    rw [hJS R₁ hR₁A]
    apply Set.Subset.antisymm
    · have hle : Submodule.span R₁ S ≤ Submodule.span R₁ {m} := Submodule.span_le.2 (fun s hs => by
        have h1 : s ∈ spanIn R S := Submodule.subset_span hs
        rw [hRS] at h1
        exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.GaussPoint.spanIn_mono hRR₁ h1)
      exact hle
    · have hmS : m ∈ spanIn R₁ S := by
        have h1 : m ∈ spanIn R {m} := Submodule.subset_span (Set.mem_singleton m)
        rw [← hRS] at h1
        exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.GaussPoint.spanIn_mono hRR₁ h1
      have hle : Submodule.span R₁ {m} ≤ Submodule.span R₁ S :=
        Submodule.span_le.2 (Set.singleton_subset_iff.2 hmS)
      exact hle
  have hmR : m ∈ R := hm.1
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.UntiltCenterComparison.untiltIdealNorm_eq_idealNorm hP₁g, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.UntiltCenterComparison.untiltIdealNorm_eq_idealNorm hPu, hPt.norm_res hWv hV'W ⟨R₁, hAV' hR₁A, hc₁⟩,
    hPt.norm_res hWv hV'W ⟨R, hAV' hRA, hRcu⟩]
  obtain ⟨⟨g₁, hg₁, e₁⟩, -⟩ := hPt.norm hWv (hV'W (hAV' hR₁A)) hc₁ (Set.finite_singleton m)
    (Set.singleton_nonempty m) (Set.singleton_subset_iff.2 (hRR₁ hmR)) hJm₁
  obtain ⟨⟨g, hg, e⟩, -⟩ := hPt.norm hWv (hV'W (hAV' hRA)) hRcu (Set.finite_singleton m)
    (Set.singleton_nonempty m) (Set.singleton_subset_iff.2 hmR) hJm
  rw [Set.mem_singleton_iff] at hg₁ hg
  subst hg₁ hg
  rw [e₁, e, hmono _ hm]

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
