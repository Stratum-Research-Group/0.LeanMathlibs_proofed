import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.TowerLeafFamily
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
open Classical

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
  [FaithfulSMul k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F} {i r₀ : ℕ} (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorTower.RadiusTorsorFrame T i r₀) (V : PerfectCompleteValuation p O)
  {nb : ℕ} {tb : Fin nb → k} {κ : Type u} [Field κ] [CharP κ p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TowerLeafDescent.nonempty_of_radiusTorsor_nonempty {V₀ : PointSpace k (T.Kf i)} (h : (radiusTorsor (T.X' i).F V₀ r₀ D.Tt).Nonempty) : V₀.Nonempty := by
  obtain ⟨R', A, m₁, m₂, ⟨hA, -, hAV, -⟩, -⟩ := h
  exact ⟨localizationAt A ⊥, hAV ⟨⊥, Ideal.isPrime_bot, rfl⟩⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TowerLeafDescent.isPrincipalAt_pullUp_startIdeal_over_torsor (hB : ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hTO : TorusFrameHypotheses.RadiusTorsorDominatesBase k) (hr₀ : 0 < r₀)
    {s₀ m₀ e₀ : IdealSheaf k (T.Kf i)} (hs₀q : (T.X' i).F.IsAdmissibleIdeal (T.X' i).F.X s₀)
    (hV₀o : IsOpenSubspace (normalizedBlowup (blowupLogRegularLocus (T.X' i).F s₀) m₀) (normalizedBlowup (T.X' i).F.X e₀))
    (he₀ : (T.X' i).F.IsAdmissibleIdeal (T.X' i).F.X e₀)
    (hsnc : ∀ R ∈ normalizedBlowup (blowupLogRegularLocus (T.X' i).F s₀) m₀, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal (T.X' i).F) R)
    (hV₀i : (T.X' i).F.G.IsCoveredByHomogeneousCharts (normalizedBlowup (blowupLogRegularLocus (T.X' i).F s₀) m₀)) {mt : IdealSheaf k D.K₂} {Z : PointSpace k D.K₂}
    (hZv : IsNormalVariety Z) (hZo : ToricExtension.LiesOver Z (normalizedBlowup (radiusTorsor (T.X' i).F (normalizedBlowup (blowupLogRegularLocus (T.X' i).F s₀) m₀) r₀ D.Tt) mt)) :
    ∀ R ∈ Z, IsPrincipalAt (pullToExtension (T.X' i).F.X s₀) R := by
  haveI : FaithfulSMul k (T.Kf i) := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorEquivariance.faithfulSMul_of_isScalarTower (K := K)
  haveI : FaithfulSMul k D.K₂ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorEquivariance.faithfulSMul_of_isScalarTower (K := K)
  intro R hR
  have hZt : ToricExtension.LiesOver Z (radiusTorsor (T.X' i).F (normalizedBlowup (blowupLogRegularLocus (T.X' i).F s₀) m₀) r₀ D.Tt) :=
    liesOver_trans hZo (liesOver_normalizedBlowup _ _)
  obtain ⟨R', hR', -⟩ := hZt R hR
  have hne := nonempty_of_radiusTorsor_nonempty D ⟨R', hR'⟩
  have hV₀dT : IsSncDomain (T.X' i).F (fun _ => True) (normalizedBlowup (blowupLogRegularLocus (T.X' i).F s₀) m₀) :=
    ⟨⟨normalizedBlowup (T.X' i).F.X e₀, ⟨e₀, he₀, rfl⟩, hV₀o⟩, hne, hsnc, hV₀i, trivial⟩
  obtain ⟨RV, hRV, hdV⟩ := TorusFrameHypotheses.exists_dominates_of_over_radiusTorsor hTO hr₀ D.rad (isPrincipalAt_boundaryIdeal hB (T.X' i)) hV₀dT hZt R hR
  obtain ⟨R₃, hR₃, hd3⟩ := exists_dominates_of_mem_normalizedBlowup hRV
  have hR₃n : R₃ ∈ normalizedBlowup (T.X' i).F.X s₀ := hR₃.1
  obtain ⟨R₁, hR₁, hd31⟩ := exists_dominates_of_mem_normalizedBlowup hR₃n
  obtain ⟨g, hg⟩ := (hN.var (T.X' i).F.var hs₀q.1).2.2.1 R₃ hR₃n
  have hloc3 : IsLocalSubalgebra R₃ := PullbackUnderDomination.isLocalSubalgebra_of_mem hB hV (hN.var (T.X' i).F.var hs₀q.1).1 hR₃n
  exact ⟨_, pullToExtension_eq_spanIn_singleton_of_pullback hV hI (T.X' i).F.var (isLocalSubalgebra_comapBase (PullbackUnderDomination.isLocalSubalgebra_of_mem hB hV hZv hR)) hR₁ hd31 hloc3
    (dominates_trans hdV hd3) hg⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TowerLeafDescent
