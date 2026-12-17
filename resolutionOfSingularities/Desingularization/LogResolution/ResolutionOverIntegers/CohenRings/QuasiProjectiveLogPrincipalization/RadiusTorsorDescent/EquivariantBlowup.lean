import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LogRegularBlowupOverFrames
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorFrame
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.CubeTorsorConditionsOnAllBases
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.TranscendentalTowerStep
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.DominatingIdealsOnTower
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

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CenteredMonomialBlowup end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CenteredMonomialBlowup
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EquivariantNormalizedBlowup
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution 
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CenteredMonomialBlowup
universe u

section
variable {k K K' : Type u} [CommRing k] [IsDomain k] [IsLocalRing k] [IsNoetherianRing k] [CharZero k] [Field K] [Algebra k K]
  [FaithfulSMul k K] [Field K'] [Algebra k K'] [Algebra K K'] [IsScalarTower k K K'] [FaithfulSMul k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {V : PerfectCompleteValuation p O} {mt : ℕ}
  {t : Fin mt → k} {F₀ : EquivariantBoundaryVariety k K 0} {N l : ℕ} {X : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EquivariantNormalizedBlowup.invSpace_and_equivariant_normalizedBlowup {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {e : ℕ} {sd : Fin e → k} {φ : k →+* k}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red sd t φ) (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization k) (hGO : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularLocusOpen k t)
    (hA : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariantOfStableOnBlowup k) (hBb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantClosedUnderOpenAndMonomialBlowupOverBase k)
    (hAC : MonicPolynomialsHaveRoots V) (hCy : UntiltFieldIsValued V) (hp : F₀.p = p) (hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F₀ t) (hBO : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀ (some N))
    {s m : IdealSheaf k K'} (hs : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.IsStableAdmissibleIdeal X.F (EquivariantNormalizedBlowup.stableOn V t N X) s) (hm1 : IsCoherentIdeal (blowupLogRegularLocus X.F s) m)
    (hm2 : X.F.G.IsHomogeneousIdeal (blowupLogRegularLocus X.F s) m) (hm3 : ∀ R ∈ blowupLogRegularLocus X.F s, IsMonomialIdealAt (frameBoundaryIdeal X.F) m R) :
    X.F.G.IsCoveredByHomogeneousCharts (normalizedBlowup (blowupLogRegularLocus X.F s) m) ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant V t (some N) X (normalizedBlowup (blowupLogRegularLocus X.F s) m) := by
  by_cases hne : (blowupLogRegularLocus X.F s).Nonempty
  · have hq := hs.1
    have hb0 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hB
    have hN := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties k hB hFN
    have hscX : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters X.F t := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.boundaryContainsParameters_frameOverBase hb0 hsc X
    obtain ⟨hgv, hgo, hgi⟩ := TorusFrameHypotheses.blowupLogRegularLocus_isNormalVariety hb0 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties k hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties k hB) hN hGO hscX
      (isPrincipalAt_boundaryIdeal_over hBO X) hq hne
    have inv := (hN.var hgv hm1).2.2.2 X.F.G hgi hm2
    have eG := (hA K K' p O V κ red e mt sd t φ hB hAC hCy ⟨F₀, hp, hsc, isPrincipalAt_boundaryIdeal_of_isAdmissibleBase hBO⟩ (some N) l X hBO s
      (blowupLogRegularLocus X.F s) hq hgo hne hgi (fun R hR => hR.2) (stableOn_blowupLogRegularLocus hs.2)).1
    exact ⟨inv, (hBb K K' p O V κ red e mt sd t φ hB hAC hCy ⟨F₀, hp, hsc, isPrincipalAt_boundaryIdeal_of_isAdmissibleBase hBO⟩ (some N) l X hBO (normalizedBlowup X.F.X s) (blowupLogRegularLocus X.F s) ⟨s, hq, rfl⟩ hgo
      hgi eG).2 m hm1 hm2 hm3⟩
  · rw [StableExtensionAtLevel.normalizedBlowup_eq_empty_of_not_nonempty m hne]
    exact ⟨LevelConditions.isCoveredByHomogeneousCharts_empty _, equivariant_empty⟩
end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EquivariantNormalizedBlowup

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CenteredMonomialBlowup
universe u

variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {e mt : ℕ} (sd : Fin e → k) (t : Fin mt → k) (φ : k →+* k)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.equivariantBlowupOver_of_toric (hTP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricPrincipalizationOfGoodOverBase k t) (hGO : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularLocusOpen k t)
    (hLC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.IsLogBlowupTransOfGoodOverBase k t) (hMX : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsPersistentMinimalExpansion k t)
    (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantOpenExtendsToStable k) (hA : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariantOfStableOnBlowup k) (hBb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantClosedUnderOpenAndMonomialBlowupOverBase k) : StableStepOnOverFrames k p κ red sd t φ := by
  intro hB K K' _ _ _ _ _ _ _ _ O _ _ _ V F₀ N l X hp hsc hBO hCy hcard hAC _ hBig s J hs hJ
  haveI : IsDomain k := hB.isDomain
  haveI : IsNoetherianRing k := hB.isNoetherianRing_of_frobeniusLiftBase
  haveI : CharZero k := hB.charZero
  have hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization k := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ k red e mt sd t φ hB
  haveI : Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite k) := ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizationFinite k hB hFN⟩
  have hscX : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters X.F t := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.boundaryContainsParameters_frameOverBase (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hB) hsc X
  obtain ⟨s', m, hs', hm1, hm2, hm3, hUo, hsnc, hpr, htop, hlast⟩ :=
    exists_monomialBlowup_isStrictNormalCrossings_centered hTP hGO hLC X.F hscX (EquivariantNormalizedBlowup.isPrincipalAt_boundaryIdeal_over hBO X) hs.1 hJ.1
  obtain ⟨hinv, heqv⟩ := EquivariantNormalizedBlowup.invSpace_and_equivariant_normalizedBlowup hB hFN hGO hA hBb hAC hCy hp hsc hBO hs hm1 hm2 hm3
  obtain ⟨r, hr, hro⟩ := hE K K' p O V κ red e mt sd t φ hB hAC hCy hcard.2 ⟨F₀, hp, hsc, EquivariantNormalizedBlowup.isPrincipalAt_boundaryIdeal_of_isAdmissibleBase hBO⟩ N l X hBO
    hBig s' _ hs' hUo ⟨_, htop⟩ hinv heqv
  refine ⟨r, m, ⟨hr.1, hr.2⟩, hm1, hm2, hm3, hro, hsnc, hpr, ?_⟩
  rintro w hw hc
  obtain ⟨h1, hcU, h3⟩ := hlast w hw hc
  refine ⟨?_, h3 r hr.1 hro.1⟩
  obtain ⟨R, hR, hG, hcR, T', hT'⟩ := h1
  exact LevelConditions.isDominatedByMonomials_of_isSeenMonomiallyAt (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeTowerExtension.isSeenMonomiallyTransfers_of_logRegularLocusOpen hB hFN hMX hGO K' l X.F s s' r _ w
    (EquivariantNormalizedBlowup.isPrincipalAt_boundaryIdeal_over hBO X) hscX hs.1 hs' hr.1 hUo hro heqv.1 hw.1 hcU ⟨R, ⟨hR, hG⟩, hcR, T', hT'⟩)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.AllBasesReduction
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u
variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {e mt : ℕ} (sd : Fin e → k) (t : Fin mt → k) (φ : k →+* k)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.AllBasesReduction.equivariantBlowupOverBase_of_toric (hT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricClosingProperties k t) (hTP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricPrincipalizationOfGoodOverBase k t) (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantOpenExtendsToStable k)
    (hA : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariantOfStableOnBlowup k) (hBb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantClosedUnderOpenAndMonomialBlowupOverBase k) : RadiusTorsorStabilizationOnAllBases k p κ red sd t φ := by
  intro hR K _ _ _ O _ _ _ V B T _ hGV hOK i r₀ D
  have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.faithfulSMul_field T i
  have : FaithfulSMul k D.K₂ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DominatingIdealsOnTower.faithfulSMul_of_isScalarTower (K := T.Kf i) D.K₂
  exact OrderReductionOnBalls.equivariantBlowupOver_of_toric k p κ red sd t φ hTP hT.goodOpen hT.isLogBlowupTransOfGoodOverBase hT.existsPersistentMinimalExpansion hE hA hBb hR K D.K₂ O V B.F B.N (i+1)
    D.X2 hOK.1 hOK.2.1 ⟨B.N_pos, B.snc⟩ hGV.2.2.1 hGV.2.2.2.1
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.AllBasesReduction
