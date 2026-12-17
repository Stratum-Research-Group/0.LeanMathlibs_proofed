import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RefinedDescentSpaces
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
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
  [FaithfulSMul k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F} {i r₀ : ℕ} (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorTower.RadiusTorsorFrame T i r₀) (V : PerfectCompleteValuation p O)
  {nb : ℕ} {tb : Fin nb → k} {κ : Type u} [Field κ] [CharP κ p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TowerLeafDescent.isNormalVariety_normalizedBlowup_of_isMonomialIdealAt (hB : ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hMo : ModelProperties k) (hAC : MonicPolynomialsHaveRoots V)
    (hT1 : RadiusHypothesisPersists (Vp := V) (t := tb) D.X2.F (RadiusTorsorTower.torsorOpenMoves D V tb) (RadiusTorsorTower.IsTorsorEquivariant D V tb))
    (hEK : EquivarianceIsPreserved (Vp := V) (t := tb) D.X2.F (RadiusTorsorTower.torsorOpenMoves D V tb) (RadiusTorsorTower.IsTorsorEquivariant D V tb)) {I' : IdealSheaf k (T.Kf i)} {Vb Y : PointSpace k D.K₂}
    (hOK : RadiusTorsorTower.IsTowerLevel D V tb I' Vb Y) (hne : Y.Nonempty) {mm : IdealSheaf k D.K₂} (h1 : IsCoherentIdeal Y mm) (h2 : D.X2.F.G.IsHomogeneousIdeal Y mm)
    (h3 : ∀ R ∈ Y, IsMonomialIdealAt (frameBoundaryIdeal D.X2.F) mm R) (hsnc : ∀ R ∈ normalizedBlowup Y mm, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal D.X2.F) R) :
    IsNormalVariety (normalizedBlowup Y mm) ∧ D.X2.F.G.IsCoveredByHomogeneousCharts (normalizedBlowup Y mm) ∧
      ((normalizedBlowup Y mm).Nonempty → IsSncDomain D.X2.F (RadiusTorsorTower.IsTorsorEquivariant D V tb) (normalizedBlowup Y mm)) ∧
      (∀ J : IdealSheaf k (T.Kf i), (∀ R ∈ Y, IsPrincipalAt (pullToExtension (T.X' i).F.X J) R) →
        ∀ R ∈ normalizedBlowup Y mm, IsPrincipalAt (pullToExtension (T.X' i).F.X J) R) ∧
      (∀ w₂ ∈ D.X2.F.tube D.X2.F.X, ∀ R ∈ Y, w₂.IsCentredAt R → ∃ R' ∈ normalizedBlowup Y mm, w₂.IsCentredAt R') ∧
      ToricExtension.LiesOver (normalizedBlowup Y mm) Y := by
  haveI : FaithfulSMul k (T.Kf i) := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorEquivariance.faithfulSMul_of_isScalarTower (K := K)
  haveI : FaithfulSMul k D.K₂ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorEquivariance.faithfulSMul_of_isScalarTower (K := K)
  have hYv := isNormalVariety_liesOver_of_isTowerLevel D V hV hMo hOK hne
  have hnv := hN.var hYv.1 h1
  have hinv := hnv.2.2.2 D.X2.F.G hYv.2.2 h2
  refine ⟨hnv.1, hinv, fun hne' => ?_, fun J hJ R hR => ?_, fun w₂ hw R hR hc => ?_, liesOver_normalizedBlowup _ _⟩
  · have hw := hT1 hAC hEK Y (normalizedBlowup Y mm) (pullback Vb (RadiusTorsorTower.radiusVarIdeal D)) mm r₀
      hOK.2.1 (Or.inr ⟨mm, h1, h2, h3, rfl⟩) hinv hsnc
    exact ⟨hw.1, hne', hw.2.1, hw.2.2.1, hw.2.2.2.1⟩
  · obtain ⟨R', hR', hd⟩ := exists_dominates_of_mem_normalizedBlowup hR
    obtain ⟨R₁, hR₁, hd₁⟩ := exists_dominates_of_isUnitRadiusQuotient hOK.2.2.1 hR'
    exact isPrincipalAt_pullToExtension_of_dominates hV (T.X' i).F.var hd (isLocalSubalgebra_comapBase (PullbackUnderDomination.isLocalSubalgebra_of_mem hB hV hnv.1 hR))
      (isLocalSubalgebra_comapBase (PullbackUnderDomination.isLocalSubalgebra_of_mem hB hV hYv.1 hR')) hR₁ hd₁ (hJ R' hR')
  · obtain ⟨⟨Wm, hWm, hVW⟩, -⟩ := hOK.2.1
    exact exists_isCentredAt_normalizedBlowup hN hMo hWm hVW hYv.2.2 (isAdmissibleIdeal_of_isMonomialIdealAt hV hI hYv.1 h1 h2 h3) hw hR hc

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TowerLeafDescent
