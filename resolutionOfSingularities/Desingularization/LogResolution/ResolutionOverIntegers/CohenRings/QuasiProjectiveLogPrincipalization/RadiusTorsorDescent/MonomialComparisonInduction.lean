import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BoundaryVarietyAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.WittVectorDVR
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.ResidueFieldCardinality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.CubeTowerRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.InterpolatingStableIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.CubeInterpolatingIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.SncStableIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.CubeTower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.JacobianBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelOverTower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.DimAddPDegreeOfFiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BaseInvertibleBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FiniteNormalizationOfAdicComplete
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalAffineCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayChartCovers
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.PositivePart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.InterpolatingIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CubeTower
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StableBlowupDefs
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricExtensionAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.MonomialDominationAndCenters
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.StableOnCubePullback
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableBlowupWindow
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.WittVectorBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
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
variable {k K : Type u} [CommRing k] [IsLocalRing k] [Field K] [Algebra k K]
variable {mm : ℕ} {tt : Fin mm → k}
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {eb : ℕ} {sb : Fin eb → k} {φb : k →+* k}
variable (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F)
variable [Fact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters B.F tt)]

set_option maxHeartbeats 1600000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.monomialComparison_succ [FaithfulSMul k K] (i : ℕ) (hM : ModelProperties k) (hD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red sb tt φb) (hA : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms V tt B T)
    (hAC : MonicPolynomialsHaveRoots V) (hBoundedSeminormsArePullbacks : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks V κ) (hBE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TubeCoveredByUntiltPoints V tt (T.X' (i+1)).F) (hFin : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.FiniteTrdeg T)
    (h3 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.ExistsSncStableIdealWithSmallDefect V tt T) (h4 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.JacobianNormLowerBound V tt T i) (hCubeInterpIdeal : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeInterpolatingIdealExists V tt T i) (hG2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.LogBlowupConditionAt V tt T κ i) (hS2a : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.JacobianConditionAt V tt T i)
    (hLogBlowupEquivariant : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.LogBlowupHomogeneousEquivariant V tt T i) (hCut : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CutLocusOpenHomogeneous V tt T i) (hDominatesOfPrincipal : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.DominatesOfPrincipal V tt T i) (hJc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.JacobianNormContinuous V tt T i) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.InterpolatingStableIdealExists V tt T i := by
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.MonomialDomination.faithfulSMul_field T (i+1)
  have hFN := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ k red eb mm sb tt φb hD
  have hsc1 : BoundaryContainsParameters (T.X' (i+1)).F tt :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BaseBoundaryVariety.boundaryContainsParameters_frameOverBase (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hD) (Fact.out : BoundaryContainsParameters B.F tt) (T.X' (i+1))
  have hself := ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties k hD hFN).self (T.X' (i+1)).F).1
  obtain ⟨N1, hN1⟩ : ∃ N1 : ℕ, N1 = mm + 1 + (Algebra.trdeg k (T.Kf (i+1))).toNat + eb := ⟨_, rfl⟩
  have hδ : ∀ W, (T.X' (i+1)).F.IsBlowupModel W → ∀ R ∈ W, (1 : T.Kf (i+1)) ∉ pullback (T.X' (i+1)).F.X (T.X' (i+1)).F.π R →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DimAddPDegreeEq p R N1 := by
    rw [hN1]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.dimAddPDegreeEq_of_mem_boundary hD hFN _ hsc1
  have hR0 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.RadiusExponentDominatesDimAddPDegree p (T.X' (i+1)).F 2 (4*(N1+2)+1) := by
    intro W hW R hR h1 δ hδ'
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.DepthDimension.dimAddPDegreeEq_unique hδ' (hδ W hW R hR h1)]
  obtain ⟨ε, r, c, hε, hr, hrε, hc0, hcr, hce⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.MonomialDomination.exists_pos_exp_bounds N1 (4*(N1+2)+1) (by omega) (by omega)
  intro w hw
  obtain ⟨Ψ, hΨ, hsnc, hsd⟩ := h3 w hw ε hε
  have hPS := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.StableOnCubePullback.isSeenMonomiallyAt_self_pullback V T hM hA hΨ hsnc
  refine ⟨Ψ, hΨ, hPS (i+1), ?_⟩
  intro t K₀ ht hK₀c hK₀L hcls ⟨N₀, hN₀o, hKN₀, hN₀⟩
  rcases K₀.eq_empty_or_nonempty with hE | ⟨u₀, hu₀⟩
  · refine ⟨-7/8, -1/8, by norm_num, by norm_num, by norm_num, unitIdeal, hA.stab_one (i+2), ∅,
      @isOpen_empty _ (T.X' (i+1)).F.topology, by rw [hE], fun u _ h => absurd h (Set.notMem_empty _)⟩
  have hsTh : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsStableOnCube V tt B T (i+1) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.pullbackAlongTower T (i+1) Ψ) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.StableOnCubePullback.isStableOnCube_pullback V T hA hΨ (i+1)
  obtain ⟨s₁, m, hs₁Q, hmI, hmInv, hmMono, hVtO, hVtSnc, hVtC, hVtPS⟩ :=
    hG2 hAC hBoundedSeminormsArePullbacks hBE _ _ ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.StableOnCubePullback.frameIdeal_of_isStableOnCube V T hsTh, hsTh⟩ ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.StableOnCubePullback.frameIdeal_of_isStableOnCube V T hsTh, hsTh⟩
  have hs₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsStableOnCube V tt B T (i+1) s₁ := hs₁Q.2
  obtain ⟨hVtInv, hVtEq⟩ := hLogBlowupEquivariant _ m s₁ hsTh hs₁ hmI hmInv hmMono hVtO hVtSnc
  have hcVt : ∀ u ∈ (T.X' (i+1)).F.normSphere,
      ∃ R ∈ normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' (i+1)).F (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.pullbackAlongTower T (i+1) Ψ)) m, u.IsCentredAt R := fun u hu => by
    obtain ⟨R, hR, hc, -⟩ := hVtC u hu (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.MonomialDomination.isDominatedByMonomials_of_isSeenMonomiallyAt (hPS (i+1) u hu))
    exact ⟨R, hR, hc⟩
  have hseeTh : ∀ u ∈ (T.X' (i+1)).F.normSphere, IsSeenMonomiallyAt (T.X' (i+1)).F (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.pullbackAlongTower T (i+1) Ψ) s₁ u ∧
      IsSeenMonomiallyAt (T.X' (i+1)).F s₁ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.pullbackAlongTower T (i+1) Ψ) u := fun u hu => by
    obtain ⟨R, hR, hc, -⟩ := hPS (i+1) u hu
    obtain ⟨h1, h2⟩ := hVtPS u hu ⟨R, hR, hc⟩
    exact ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.MonomialDomination.isSeenMonomiallyAt_of_isDominatedByMonomials h1, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.MonomialDomination.isSeenMonomiallyAt_of_isDominatedByMonomials h2⟩
  have hts₁ : ∀ u ∈ N₀ ∩ (T.X' (i+1)).F.normSphere, IsSeenMonomiallyAt (T.X' (i+1)).F t s₁ u := fun u hu =>
    hA.ps_trans (i+1) ⟨_, hsTh⟩ ⟨t, ht⟩ s₁ hs₁ ⟨u, hu.2⟩ (hN₀ u hu) (hseeTh u hu.2).1
  obtain ⟨t', m', ht'Q, hm'I, hm'Inv, hm'Mono, hWO, hWSnc, hWC, hWPS⟩ :=
    hG2 hAC hBoundedSeminormsArePullbacks hBE t s₁ ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.StableOnCubePullback.frameIdeal_of_isStableOnCube V T ht, ht⟩ hs₁Q
  have ht' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsStableOnCube V tt B T (i+1) t' := ht'Q.2
  obtain ⟨hV'O, hV'Inv, hV'Eq⟩ :=
    hCut t m' t' s₁ _ ht ht' hs₁ hm'I hm'Inv hm'Mono hWO hWSnc hVtO hVtInv hVtEq
  have htube : N₀ ∩ (T.X' (i+1)).F.normSphere ⊆ (T.X' (i+1)).F.tube
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.cutLocus T i t m' s₁ (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' (i+1)).F (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.pullbackAlongTower T (i+1) Ψ)) m)) := by
    intro u hu
    obtain ⟨R, hR, hc, hPr⟩ := hWC u hu.2 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.MonomialDomination.isDominatedByMonomials_of_isSeenMonomiallyAt (hts₁ u hu))
    obtain ⟨R₀, hR₀, hc₀⟩ := hcVt u hu.2
    exact ⟨hu.2.1.1, hu.2.1.2.1, R, ⟨hR, hPr, R₀, hR₀,
      hDominatesOfPrincipal t' s₁ R R₀ u ht' hs₁ (hWO.1 hR) (hWSnc R hR) hPr (hVtO.1 hR₀) hu.2 hc hc₀⟩, hc⟩
  set Vt := normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' (i+1)).F (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.pullbackAlongTower T (i+1) Ψ)) m with hVt
  set V' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.cutLocus T i t m' s₁ Vt with hV'
  have hDVt : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+1)) Vt := by
    obtain ⟨R₀, hR₀, -⟩ := hcVt u₀ (hK₀L hu₀)
    exact ⟨⟨_, ⟨s₁, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.StableOnCubePullback.frameIdeal_of_isStableOnCube V T hs₁, rfl⟩, hVtO⟩, ⟨R₀, hR₀⟩, hVtSnc, hVtInv, hVtEq⟩
  have hDV' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+1)) V' := by
    obtain ⟨-, -, R, hR, -⟩ := htube ⟨hKN₀ hu₀, hK₀L hu₀⟩
    exact ⟨⟨_, ⟨t', Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.StableOnCubePullback.frameIdeal_of_isStableOnCube V T ht', rfl⟩, hV'O⟩, ⟨R, hR⟩, fun R hR => hWSnc R hR.1, hV'Inv, hV'Eq⟩
  have hLies : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.LiesOver V' Vt := fun R hR => hR.2.2
  obtain ⟨⟨Jc, hJcM, hJac⟩, -, -⟩ := hS2a hAC Vt V' ⟨hDVt.1, hDVt.2.1, hDVt.2.2.1, hDVt.2.2.2.1⟩
    ⟨hDV'.1, hDV'.2.1, hDV'.2.2.1, hDV'.2.2.2.1⟩ hLies
  have hJK : ∀ u ∈ K₀, c < idealNorm V' Jc u := by
    intro u hu
    have huL := hK₀L hu
    obtain ⟨P, hP⟩ := hBE u ⟨huL.1, by rw [huL.2]; exact (Real.exp_lt_exp.2 (by norm_num : (-1:ℝ) < 0)).trans_eq Real.exp_zero⟩
    have hπ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (T.X' (i+1)).F.X (T.X' (i+1)).F.π P < 1 := by
      rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.MonomialDomination.untiltIdealNorm_eq_idealNorm_of_liesOver V hP, huL.2]; exact (Real.exp_lt_exp.2 (by norm_num : (-1:ℝ) < 0)).trans_eq Real.exp_zero
    obtain ⟨-, -, R, hR, hc⟩ := htube ⟨hKN₀ hu, huL⟩
    have hPZ : P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.boundaryPoints (Vp := V) (t := tt) (T.X' (i+1)).F V' :=
      ⟨⟨hP.1 ▸ huL.1.1, hP.1 ▸ huL.1.2.1, ⟨R, hR, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.MonomialDomination.isCenter_iff_isCenteredAt_of_liesOver V hP R).2 hc⟩, hπ⟩, hπ⟩
    have h4' := h4 w ε Ψ m t' Vt V' hw hε hΨ hsnc hsd hmI hmInv hmMono ⟨subset_rfl, hVtO.2⟩ hDVt ht' hV'O
      hDV' hLies P hPZ ⟨u, huL, hP, hcls u hu⟩ _ (hJac P hPZ) N1 (fun R hR h1 => ⟨N1, le_rfl, hδ _ hself R hR h1⟩) r hr hrε
    rw [← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.MonomialDomination.untiltIdealNorm_eq_idealNorm_of_liesOver V hP]; exact lt_of_lt_of_le hcr h4'
  let S : Set (Set (LocalSeminorm k (T.Kf (i+1)))) := {U | @IsOpen _ (T.X' (i+1)).F.topology U ∧
    ∀ w ∈ U, w ∈ (T.X' (i+1)).F.normSphere → w ∈ (T.X' (i+1)).F.tube V' → c < idealNorm V' Jc w}
  have hN₁o : @IsOpen _ (T.X' (i+1)).F.topology (N₀ ∩ ⋃₀ S) :=
    @IsOpen.inter _ (T.X' (i+1)).F.topology _ _ hN₀o (@isOpen_sUnion _ (T.X' (i+1)).F.topology _ fun U hU => hU.1)
  have hKN₁ : K₀ ⊆ N₀ ∩ ⋃₀ S := fun u hu => by
    refine ⟨hKN₀ hu, ?_⟩
    obtain ⟨U, hUo, huU, hU⟩ :=
      hJc V' t' Jc ht' hV'O hJcM u (hK₀L hu) (htube ⟨hKN₀ hu, hK₀L hu⟩) c (hJK u hu)
    exact ⟨U, ⟨hUo, hU⟩, huU⟩
  have htube1 : (N₀ ∩ ⋃₀ S) ∩ (T.X' (i+1)).F.normSphere ⊆ (T.X' (i+1)).F.tube V' := fun u hu => htube ⟨hu.1.1, hu.2⟩
  have hbd : ∀ u ∈ (N₀ ∩ ⋃₀ S) ∩ (T.X' (i+1)).F.normSphere, Real.exp (-1) < idealNorm V' Jc u ^ (2 * (4*(N1+2)+1)) := by
    rintro u ⟨⟨hu0, U, ⟨-, hU⟩, huU⟩, huL⟩
    exact lt_trans hce (pow_lt_pow_left₀ (hU u huU huL (htube ⟨hu0, huL⟩)) hc0 (by omega))
  obtain ⟨XX, hXX, N, hNo, hKN, hXXP⟩ := hCubeInterpIdeal (4*(N1+2)+1) s₁ t' Jc Vt V' K₀ (N₀ ∩ ⋃₀ S)
    (by omega) hR0 hs₁ ht' hVtO hDVt hV'O hDV' hLies (fun R hR => hR.2.1) hJcM hJac hK₀c hN₁o hKN₁
    htube1 hbd
  refine ⟨-7/8, -1/8, by norm_num, by norm_num, by norm_num, XX, hXX, N ∩ (N₀ ∩ ⋃₀ S),
    @IsOpen.inter _ (T.X' (i+1)).F.topology _ _ hNo hN₁o, fun u hu => ⟨hKN hu, hKN₁ hu⟩, ?_⟩
  intro u hu huN
  have hrL := hA.res_L (i+1) ⟨u, hu⟩
  obtain ⟨h1, h2, h3⟩ := hXXP u hu huN.1
  have up : ∀ a b, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsStableOnCube V tt B T (i+1) a → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsStableOnCube V tt B T (i+1) b → IsSeenMonomiallyAt (T.X' (i+1)).F a b (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.restrictToSubfield u) →
      IsSeenMonomiallyAt (T.X' (i+2)).F (pullToExtension (T.X' (i+1)).F.X a) (pullToExtension (T.X' (i+1)).F.X b) u :=
    fun a b ha hb h => hA.ps_up (i+1) ⟨a, ha⟩ b hb ⟨u, hu⟩ h
  have st : ∀ a, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsStableOnCube V tt B T (i+1) a → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsStableOnCube V tt B T (i+2) (pullToExtension (T.X' (i+1)).F.X a) := hA.stab_pull (i+1)
  have tr : ∀ a b J, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsStableOnCube V tt B T (i+2) a → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsStableOnCube V tt B T (i+2) b → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsStableOnCube V tt B T (i+2) J →
      IsSeenMonomiallyAt (T.X' (i+2)).F b a u → IsSeenMonomiallyAt (T.X' (i+2)).F a J u → IsSeenMonomiallyAt (T.X' (i+2)).F b J u :=
    fun a b J ha hb hJ g1 g2 => hA.ps_trans (i+2) ⟨a, ha⟩ ⟨b, hb⟩ J hJ ⟨u, hu⟩ g1 g2
  obtain ⟨hTs, hsT⟩ := hseeTh _ hrL
  obtain ⟨Rt, hRt, hct, -⟩ := hN₀ _ ⟨huN.2.1, hrL⟩
  obtain ⟨htt', ht't⟩ := hWPS _ hrL ⟨Rt, hRt, hct⟩
  refine ⟨tr _ XX _ (st _ hs₁) hXX (st _ hsTh) h1 (up _ _ hs₁ hsTh hsT), fun hl => ?_, fun hl => ?_⟩
  · obtain ⟨a1, a2⟩ := h2 hl
    exact ⟨tr _ XX _ (st _ ht') hXX (st _ ht) a1 (up _ _ ht' ht (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.MonomialDomination.isSeenMonomiallyAt_of_isDominatedByMonomials ht't)),
      tr _ _ XX (st _ ht') (st _ ht) hXX (up _ _ ht ht' (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.MonomialDomination.isSeenMonomiallyAt_of_isDominatedByMonomials htt')) a2⟩
  · obtain ⟨a1, a2⟩ := h3 hl
    exact ⟨tr _ XX _ (st _ hs₁) hXX (st _ hsTh) a1 (up _ _ hs₁ hsTh hsT),
      tr _ _ XX (st _ hs₁) (st _ hsTh) hXX (up _ _ hsTh hs₁ hTs) a2⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
