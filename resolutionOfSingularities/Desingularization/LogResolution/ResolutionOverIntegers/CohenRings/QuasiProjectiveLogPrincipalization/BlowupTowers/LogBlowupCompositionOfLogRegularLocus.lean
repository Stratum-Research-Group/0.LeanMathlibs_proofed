import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ChartAndBlowupAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UnitRadiusQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LogBlowupComposition
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.StableExtensionAtLevels
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorBlowupTower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LocalToricStructure
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.principalLocusHomogeneous_of_logGeometryFoundations (Λ : Type u) [CommRing Λ] [LogGeometryFoundations Λ] :
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LevelConditions.PrincipalLocusHomogeneous Λ := by
  intro K _ _ _ j F W D J hW hDW hDinv hJ
  obtain ⟨hWv, hWinv, -⟩ := (ModelAxioms.modelProperties Λ).var hW
  have hWW : IsOpenSubspace W W := ⟨subset_rfl, fun _ hR => (ModelAxioms.varietyProperties Λ).pt hWv hR⟩
  have hq := (ModelAxioms.pullbackQuotientProperty Λ) K j F W W J hW hWW hJ
  have hNinv := ((ModelAxioms.normalizedBlowupProperties Λ).var hWv hq.1).2.2.2 F.G hWinv hq.2.1
  have heq : {R | R ∈ D ∧ IsPrincipalAt (pullback F.X J) R} = D ∩ normalizedBlowup W (pullback F.X J) := by
    ext R
    constructor
    · rintro ⟨hR, hP⟩
      exact ⟨hR, ((ModelAxioms.normalizedBlowupProperties Λ).of_princ hWv hq.1 (hDW.1 hR)).2 hP⟩
    · rintro ⟨hR, hN⟩
      exact ⟨hR, ((ModelAxioms.normalizedBlowupProperties Λ).of_princ hWv hq.1 (hDW.1 hR)).1 hN⟩
  rw [heq]
  exact (ModelAxioms.intersectionInvariance Λ) K j F.G D _ hDinv hNinv

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.logBlowupCompEqLogBlowup_of_logRegularLocusOpen (Λ : Type u) [CommRing Λ] [LogGeometryFoundations Λ]
    {nb : ℕ} {tb : Fin nb → Λ} (hLC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.IsLogBlowupTransOfGoodOverBase Λ tb) (hGO : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularLocusOpen Λ tb) : LogBlowupCompEqLogBlowup Λ tb := by
  intro K _ _ _ j F hsc hπ s m mm hs hm hminv hmm0 _ hmm hmminv hmmm
  rcases (blowupLogRegularLocus F s).eq_empty_or_nonempty with he | hne
  · have h0 : normalizedBlowup (blowupLogRegularLocus F s) m = ∅ := by
      rw [he]; ext R; simp [normalizedBlowup]
    refine ⟨m, hm, hminv, hmm0, ?_⟩
    rw [h0]; ext R; simp [normalizedBlowup]
  obtain ⟨hgv, hgo, hgi⟩ := TorusFrameHypotheses.blowupLogRegularLocus_isNormalVariety (ModelAxioms.chartAxioms Λ) (ModelAxioms.varietyProperties Λ) (ModelAxioms.idealSheafProperties Λ) (ModelAxioms.normalizedBlowupProperties Λ) hGO hsc hπ hs hne
  have hW : F.IsBlowupModel (normalizedBlowup F.X s) := ⟨s, hs, rfl⟩
  obtain ⟨-, -, hmod, -⟩ := (ModelAxioms.modelProperties Λ).var hW
  have hG : IsGoodOverBase F.X F.π (blowupLogRegularLocus F s) :=
    ⟨F.var, F.idl, hgv, fun R hR => hmod.1 R (hgo.1 hR), fun R hR => hR.2⟩
  obtain ⟨m'', h1, h2, h3⟩ := hLC K F.X F.π (blowupLogRegularLocus F s) (normalizedBlowup (blowupLogRegularLocus F s) m)
    (normalizedBlowup (normalizedBlowup (blowupLogRegularLocus F s) m) mm) F.p F.p_prime F.p_nonunit F.pπ hsc hG
    (fun R hR => Or.inl (TorusFrameHypotheses.isPrincipalAt_pullback_boundaryIdeal (ModelAxioms.chartAxioms Λ) (ModelAxioms.idealSheafProperties Λ) hπ s R (hgo.1 hR)))
    ⟨m, hm, hmm0, rfl⟩ ⟨mm, hmm, hmmm, rfl⟩
  exact ⟨m'', h1, (ModelAxioms.monomialInvariance Λ) K j F (normalizedBlowup F.X s) _ m'' hW hgo hgi (fun R hR => hR.2) h1 h2,
    h2, h3.symm⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
