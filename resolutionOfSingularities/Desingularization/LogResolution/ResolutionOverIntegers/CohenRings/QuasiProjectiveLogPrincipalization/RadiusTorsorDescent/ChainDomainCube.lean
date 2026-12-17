import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.QuasiProjectiveCubeData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.StableExtensionAtLevels
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LogBlowupEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantBlowupStability
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FramePointsOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FiniteNormalizationOfAdicComplete
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.TorusDescentFrobeniusLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.ExcellenceHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.AdmissibleIdealPullToCube
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GeometricInputs
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.MonomialConditionOnBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.CubeChartConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.CubeHomogeneousCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.CenteredTubePoints.EquivariantCubeOfChainDomain
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

theorem boundaryContainsParameters_frameOverBase {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
    [Algebra K K'] [IsScalarTower k K K'] (hBase : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {mt : ℕ} {t : Fin mt → k}
    (F₀ : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0) (h₀ : BoundaryContainsParameters F₀ t) {l : ℕ} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K') : BoundaryContainsParameters X'.F t := by
  intro R hR i
  rw [X'.piEq R hR]
  obtain ⟨-, R1, hR1, hd1⟩ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.framePointsLieOverBase_of_chartAxioms k hBase K K' F₀ l X' R hR
  unfold pullToExtension spanIn
  apply Submodule.subset_span
  exact ⟨algebraMap k K (t i), ⟨R1, hR1, hd1, h₀ R1 hR1 i⟩, (IsScalarTower.algebraMap_apply k K K' (t i)).symm⟩

section
variable {k K : Type u} [CommRing k] [IsLocalRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {e mm : ℕ} {s : Fin e → k}
  {tt : Fin mm → k} {φ : k →+* k}
variable {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F} {i : ℕ}

theorem cubeOfChainDomainIsEquivariant [FaithfulSMul k K] (hB : FrobeniusLiftBase k p κ red s tt φ)
    (hTor : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricClosingProperties k tt) (hLogRegularLocusEquivariant : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogBlowupEquivariance.LogRegularLocusEquivariant k) (hEquivClosedUnderBlowup : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantClosedUnderOpenAndMonomialBlowupOverBase k)
    (hOK : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsAdmissibleBase k p tt B) (hG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms V tt B T)
    (hG1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.StableExtensionAtLevel.HasStableExtensionAtLevel V tt κ B T (i+1)) : CubeOfChainDomainIsEquivariant κ V tt T i := by
  intro hV U hU
  have hFN : FiniteNormalization k := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ k red e mm s tt φ hB
  have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.DescentUnitLocus.faithfulSMul_field T (i+1)
  have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.DescentUnitLocus.faithfulSMul_field T (i+2)
  let F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p tt := ⟨B.F, hOK.1, hOK.2.1, fun R hR => (B.snc R hR).2⟩
  have hsc1 : ∀ l, BoundaryContainsParameters (T.X' l).F tt := fun l =>
    boundaryContainsParameters_frameOverBase (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hB) B.F hOK.2.1 (T.X' l)
  obtain ⟨⟨W, hWm, hUW⟩, hne, hsnc, hinv, heqv⟩ := hU
  obtain ⟨s0, ⟨hsQ, hsS⟩, hUs⟩ := hG1 hV.1 hV.2.1 (hV.2.2.2.2 (i+1) (T.Kf (i+1)) (T.X' (i+1))) U W hWm hUW hne hinv
    (fun R hR => Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalPullbackProducts.good_of_snc (hsnc R hR)) heqv
  have hsS' : IsStableOnCube V tt B T (i+1) s0 := hsS
  obtain ⟨htr, hadj, hX1, hπ1, -, hG1', hμ1⟩ := T.isCubeOf (i+1)
  have hX1' : (T.X' (i+2)).F.X = cube (T.X' (i+1)).F.X (T.X' (i+1)).F.π 1 (T.μ (i+1)) := hX1
  have hπ1' : ∀ R' ∈ (T.X' (i+2)).F.X, (T.X' (i+2)).F.π R' = pullToExtension (T.X' (i+1)).F.X (T.X' (i+1)).F.π R' := hπ1
  have hupS : IsStableOnCube V tt B T (i+2) (pullToExtension (T.X' (i+1)).F.X s0) := hG.stab_pull (i+1) _ hsS'
  have hupQ : (T.X' (i+2)).F.IsAdmissibleIdeal (T.X' (i+2)).F.X (pullToExtension (T.X' (i+1)).F.X s0) := ⟨hupS.1, hupS.2.1, hupS.2.2.1⟩
  have hW1 : (T.X' (i+2)).F.IsBlowupModel (normalizedBlowup (T.X' (i+2)).F.X (pullToExtension (T.X' (i+1)).F.X s0)) := ⟨_, hupQ, rfl⟩
  have hCW : normalizedBlowup (T.X' (i+2)).F.X (pullToExtension (T.X' (i+1)).F.X s0) =
      cube (normalizedBlowup (T.X' (i+1)).F.X s0) (pullback (T.X' (i+1)).F.X (T.X' (i+1)).F.π) 1 (T.μ (i+1)) := by
    rw [hX1']
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.toricExtensionBlowupComm k hB hFN (T.Kf (i+1)) (i+1) (T.X' (i+1)).F 1 one_pos (T.Kf (i+2)) (T.μ (i+1)) htr hadj s0 hsQ
  obtain ⟨-, hiff, hCuo, hCuinv⟩ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.HomogeneousCubeCharts.cube_isOpenSubspace_and_isCoveredByHomogeneousCharts (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties k hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties k hB hFN)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.frameOfHomogeneousOpen k hB hFN) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.toricExtensionIsVariety k hB hFN) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.toricExtensionDominatesUnique k hB)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.toricExtensionGradingExists k hB) (T.X' (i+1)).F (T.μ (i+1)) (T.X' (i+2)).F.G hG1' hμ1 htr hadj hsQ hUs hne hinv
  have hCuo' : IsOpenSubspace (cube U (pullback (T.X' (i+1)).F.X (T.X' (i+1)).F.π) 1 (T.μ (i+1)))
      (normalizedBlowup (T.X' (i+2)).F.X (pullToExtension (T.X' (i+1)).F.X s0)) := by rw [hCW]; exact hCuo
  have hsncB : ∀ R ∈ B.F.X, IsPrincipalAt B.F.π R := fun R hR => (B.snc R hR).2
  have hgood : ∀ R' ∈ cube U (pullback (T.X' (i+1)).F.X (T.X' (i+1)).F.π) 1 (T.μ (i+1)),
      IsLogRegular (pullback (T.X' (i+2)).F.X (T.X' (i+2)).F.π) R' := by
    intro R' hR'
    obtain ⟨-, R₃, hR₃, hd3⟩ := (hiff R').1 hR'
    have hg := hTor.isLogRegular_cube (T.Kf (i+1)) (i+1) (T.X' (i+1)).F (hsc1 (i+1)) 1 one_pos (T.Kf (i+2)) (T.μ (i+1)) htr hadj
      s0 hsQ R₃ (hUs.1 hR₃) (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalPullbackProducts.good_of_snc (hsnc R₃ hR₃)) (hsnc R₃ hR₃).2 R'
      (by rw [← hX1']; exact hCuo'.1 hR') hd3
    rw [← hX1', ← Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.HomogeneousCubeCharts.pullback_congr (fun R hR => hπ1' R hR)] at hg
    exact hg
  have hGE := hLogRegularLocusEquivariant K (T.Kf (i+2)) p O V κ red e mm s tt φ hB hV.1 hV.2.2.1 F₀ B.N (i+2) (T.X' (i+2))
    ⟨B.N_pos, B.snc⟩ (hV.2.2.2.2 (i+2) (T.Kf (i+2)) (T.X' (i+2))) (pullToExtension (T.X' (i+1)).F.X s0) ⟨hupQ, hupS⟩
  have hGo : IsOpenSubspace (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' (i+2)).F (pullToExtension (T.X' (i+1)).F.X s0))
      (normalizedBlowup (T.X' (i+2)).F.X (pullToExtension (T.X' (i+1)).F.X s0)) := by
    have e : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' (i+2)).F (pullToExtension (T.X' (i+1)).F.X s0) =
        {R ∈ normalizedBlowup (T.X' (i+2)).F.X (pullToExtension (T.X' (i+1)).F.X s0) | IsLogRegularPrincipal (pullback (T.X' (i+2)).F.X (T.X' (i+2)).F.π) R} := by
      ext R
      exact ⟨fun h => ⟨h.1, h.2, (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalPullbackProducts.pullback_boundaryIdeal_principal_monomial_of_isModel (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties k hB)
        (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties k hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties k hB hFN) hsncB (T.X' (i+2)) hW1 h.1).1⟩, fun h => ⟨h.1, h.2.1⟩⟩
    rw [e]; exact hTor.goodPOpen (T.Kf (i+2)) (i+2) (T.X' (i+2)).F (hsc1 (i+2)) _ hW1
  exact (hEquivClosedUnderBlowup K (T.Kf (i+2)) p O V κ red e mm s tt φ hB hV.1 hV.2.2.1 F₀ (some B.N) (i+2) (T.X' (i+2)) ⟨B.N_pos, B.snc⟩ _ _ hW1
    hGo hGE.1 hGE.2).1 _ ⟨fun R' h => ⟨hCuo'.1 h, hgood R' h⟩, hCuo.2⟩ hCuinv
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.CenteredTubePoints.EquivariantCubeOfChainDomain
