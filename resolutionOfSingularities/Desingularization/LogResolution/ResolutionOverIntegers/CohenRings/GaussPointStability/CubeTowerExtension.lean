import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.TorusDescentFrobeniusLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RadiusTorsorBoundaryPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PointwiseGermSlice
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LogBlowupCenterOfOpenLocus
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GlobalStabilization
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.GermBaseDefs
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.PointwiseSlice
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SliceMonomialBounds
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BlowupCenterIntersection
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GlobalStabilization
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FramePointsOverBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeTowerExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GermSlice
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem extendsToStableIdeal_of_isSeenMonomiallyTransfers [FaithfulSMul k K] [IsLocalRing k] {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {e m : ℕ}
    {s : Fin e → k} {t : Fin m → k} {φ : k →+* k} (hW : FrobeniusLiftBase k p κ red s t φ) (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantOpenExtendsToStable k)
    (hX : IsSeenMonomiallyTransfersAcrossBlowups k t) (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K) (T : CubeTower B.F)
    (hV : IsGoodPerfectValuation k p κ t V B) (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsAdmissibleBase k p t B) : ExtendsToStableIdeal V t B T := by
  intro i I U hIq hUo hne hinv heq
  have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.DescentUnitLocus.faithfulSMul_field T i
  have hBase := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hW
  have hVar := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties k hW
  have hId := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties k hW
  have hsnc : ∀ R ∈ B.F.X, IsPrincipalAt B.F.π R := fun R hR => (B.snc R hR).2
  have hπX : ∀ R ∈ (T.X' i).F.X, IsPrincipalAt (T.X' i).F.π R := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.isPrincipalAt_boundaryIdeal_frameOverBase hBase hsnc (T.X' i)
  have hscX : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters (T.X' i).F t := by
    intro R hR i'
    rw [(T.X' i).piEq R hR]
    obtain ⟨-, R1, hR1, hd1⟩ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.framePointsLieOverBase_of_chartAxioms k hBase K (T.Kf i) B.F i (T.X' i) R hR
    unfold pullToExtension spanIn
    apply Submodule.subset_span
    exact ⟨algebraMap k K (t i'), ⟨R1, hR1, hd1, hB.2.1 R1 hR1 i'⟩, (IsScalarTower.algebraMap_apply k K (T.Kf i) (t i')).symm⟩
  obtain ⟨hAC, -, hCy, hcard, hBig⟩ := hV
  let F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t := ⟨B.F, hB.1, hB.2.1, fun R hR => (B.snc R hR).2⟩
  obtain ⟨r, hst, hro⟩ := hE K (T.Kf i) p O V κ red e m s t φ hW hAC hCy hcard.2 F₀ B.N i (T.X' i)
    ⟨B.N_pos, B.snc⟩ (hBig i (T.Kf i) (T.X' i)) I U hIq hUo hne hinv heq
  refine ⟨⟨r, hst.2⟩, hro, fun s w hc hsI => ?_⟩
  exact hX (T.Kf i) i (T.X' i).F s.1 I r U w.1 hπX hscX ⟨s.2.1, s.2.2.1, s.2.2.2.1⟩ hIq hst.1 hUo hro heq.1 w.2.1 hc
    hsI
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeTowerExtension
