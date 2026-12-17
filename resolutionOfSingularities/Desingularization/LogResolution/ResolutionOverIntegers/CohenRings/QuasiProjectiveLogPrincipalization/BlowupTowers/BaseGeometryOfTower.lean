import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.DescentDomains
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LiesOver
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.DominatingIdealsOnTower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DominatingIdealsOnTower end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DominatingIdealsOnTower
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.DescentDomains
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DominatingIdealsOnTower
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

section
variable {k : Type u} [CommRing k] [IsLocalRing k] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : k →+* κ} {e m : ℕ} {s : Fin e → k} {t : Fin m → k} {φ : k →+* k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.DescentDomains.idealCondition_of_stableOnTower {K : Type u} [Field K] [Algebra k K] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    {V : PerfectCompleteValuation p O} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : CubeTower B.F} {i : ℕ}
    {J : IdealSheaf k (T.Kf i)} (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsStableOnCube V t B T i J) : (T.X' i).F.IsAdmissibleIdeal (T.X' i).F.X J :=
  ⟨h.1, h.2.1, h.2.2.1⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.DescentDomains.baseGeometry_of_towerConstruction (hFN : FiniteNormalization k) (hDescentDomains : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.DescentDomains.ExistsDescentDomainsOnCubeTower k p κ red s t φ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.ExistsDominatingIdealsOnCubeTower k p κ red s t φ := by
  intro hB K _ _ _ O _ _ _ V B T hAx hGV hOK i n s₀ I ψn ψd sl Dn Dd a' a U₀ U hs₀ hI' hψn hψd hs hDn hDd ha
    hU₀ hU h1 h2 h3
  have hV : VarietyProperties k := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties k hB
  have hI : IdealSheafProperties k := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties k hB
  have hN : NormalizedBlowupProperties k := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties k hB hFN
  have hPt : ValuativePointProperties k := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties k hB
  have : FaithfulSMul k (T.Kf i) := faithfulSMul_of_isScalarTower (K := K) (T.Kf i)
  obtain ⟨t₀, tl, D₀, D, ht₀, ht, hD₀, hD, hP₀, hP, hc₀, h3rd, hcl⟩ :=
    hDescentDomains hB K O V B T hAx hGV hOK i n s₀ I ψn ψd sl Dn Dd a' a U₀ U hs₀ hI' hψn hψd hs hDn hDd ha hU₀ hU h1 h2 h3
  have hXv : IsNormalVariety (T.X' i).F.X := (T.X' i).F.var
  have qt₀ := idealCondition_of_stableOnTower ht₀
  have qI := idealCondition_of_stableOnTower hI'
  have qs₀ := idealCondition_of_stableOnTower hs₀
  refine ⟨t₀, tl, ht₀, ht, fun w hw => ?_, fun l => ⟨fun w hw => ?_, fun w hw hle => ?_⟩⟩
  · obtain ⟨R, hR, hc⟩ := hc₀ w hw
    obtain ⟨hG, hPrincipalAt, hPs⟩ := hP₀ R hR
    exact ⟨isSeenMonomiallyAt_of_isDominatedByMonomials (TorusFrameDescent.isDominatedByMonomials_of_isPrincipalAt hV hI hN hPt qt₀ qI (hD₀ hR) hG hc hPrincipalAt),
      isSeenMonomiallyAt_of_isDominatedByMonomials (TorusFrameDescent.isDominatedByMonomials_of_isPrincipalAt hV hI hN hPt qt₀ qs₀ (hD₀ hR) hG hc hPs), h3rd w hw⟩
  · obtain ⟨R, hR, hc⟩ := (hcl l).1 w hw
    obtain ⟨hG, hPrincipalAt⟩ := hP l R hR
    exact isSeenMonomiallyAt_of_isDominatedByMonomials (TorusFrameDescent.isDominatedByMonomials_of_isPrincipalAt hV hI hN hPt (idealCondition_of_stableOnTower (ht l)) qI (hD l hR) hG hc hPrincipalAt)
  · obtain ⟨R, hR, hR₀, hc⟩ := (hcl l).2 w hw hle
    obtain ⟨hG, -⟩ := hP l R hR
    have qtl := idealCondition_of_stableOnTower (ht l)
    have hpt₀ : IsPrincipalAt (pullback (T.X' i).F.X t₀) R := (hN.var hXv qt₀.1).2.2.1 R (hD₀ hR₀)
    have hptl : IsPrincipalAt (pullback (T.X' i).F.X (tl l)) R := (hN.var hXv qtl.1).2.2.1 R (hD l hR)
    exact ⟨isSeenMonomiallyAt_of_isDominatedByMonomials (TorusFrameDescent.isDominatedByMonomials_of_isPrincipalAt hV hI hN hPt qtl qt₀ (hD l hR) hG hc hpt₀),
      isSeenMonomiallyAt_of_isDominatedByMonomials (TorusFrameDescent.isDominatedByMonomials_of_isPrincipalAt hV hI hN hPt qt₀ qtl (hD₀ hR₀) hG hc hptl)⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.DescentDomains
