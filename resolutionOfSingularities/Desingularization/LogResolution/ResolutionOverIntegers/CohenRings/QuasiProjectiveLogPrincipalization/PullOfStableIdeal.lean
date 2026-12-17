import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BoundaryIdealStability
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.PrincipalBoundaryGermAxioms end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.PrincipalBoundaryGermAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Set
open Classical
universe u

section
variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {eb nb : ℕ} (sb : Fin eb → k) (tb : Fin nb → k) (φ : k →+* k)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.PullOfStableIsHomogeneous : Prop := FrobeniusLiftBase k p κ red sb tb φ → ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K)
    (T : CubeTower B.F), IsGoodPerfectValuation k p κ tb V B → IsAdmissibleBase k p tb B →
      ∀ i a, IsStableOnCube V tb B T i a →
        (T.X' (i+1)).F.G.IsHomogeneousIdeal (T.X' (i+1)).F.X (pullToExtension (T.X' i).F.X a)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.PullOfStableNormInvariantUnderMoves : Prop := FrobeniusLiftBase k p κ red sb tb φ → ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K)
    (T : CubeTower B.F), IsGoodPerfectValuation k p κ tb V B → IsAdmissibleBase k p tb B →
      ∀ i a, IsStableOnCube V tb B T i a →
        ∀ P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube (V := V) (t := tb) (T.X' (i+1)).F (T.X' (i+1)).F.X, ∀ Q, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some B.N) (T.X' (i+1)) P Q true →
          Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (T.X' (i+1)).F.X (pullToExtension (T.X' i).F.X a) Q = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (T.X' (i+1)).F.X (pullToExtension (T.X' i).F.X a) P

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.stableOfPullToExtension_of_pullOfStable (hinv : PullOfStableIsHomogeneous k p κ red sb tb φ) (hmv : PullOfStableNormInvariantUnderMoves k p κ red sb tb φ) : StableOfPullToExtension k p κ red sb tb φ := by
  intro hR K _ _ _ O _ _ _ V B T hV hB i a ha
  have := hasBoundaryVariety_of_frobeniusLiftBase hR
  have := faithfulSMul_field T i
  have := faithfulSMul_field T (i+1)
  have hts := isTranscendentalTowerStep T i
  refine ⟨isCoherentIdeal_pullToExtension hts ha.1, hinv hR K O V B T hV hB i a ha, ?_, hmv hR K O V B T hV hB i a ha⟩
  intro R hR' f hf
  rw [(HasBoundaryVarietyAxioms.idls (k := k)).pull_self (T.X' (i+1)).F.var (T.X' (i+1)).F.idl hR'] at hf
  exact isCosupportedIn_pullToExtension hts (isCosupportedIn_boundaryIdeal_of_pullback (T.X' i).F ha.2.2.1) R hR' hf

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.baseGermConditions_of_pullOfStable_of_monomialAt (hinv : PullOfStableIsHomogeneous k p κ red sb tb φ) (hmv : PullOfStableNormInvariantUnderMoves k p κ red sb tb φ) (hup : MonomialAtPullToExtension k p κ red sb tb φ) (htr : MonomialAtTrans k p κ red sb tb φ)
    (hmd : MonomialAtLeftFactorOfMonomialAtMul k p κ red sb tb φ) (hlo : MonomialAtOfLogRatioLevelSet k p κ red sb tb φ) : BaseGermConditions k p κ red sb tb φ :=
  baseGermConditions_of_stable_of_monomialAt k p κ red sb tb φ (boundaryIdealIsStable k p κ red sb tb φ) (generatorIdealIsStable k p κ red sb tb φ) (stableOfPullToExtension_of_pullOfStable k p κ red sb tb φ hinv hmv)
    (monomialAtBoundaryOfMonomialAtOne k p κ red sb tb φ) (monomialAtCoordinateOfMonomialAtOne k p κ red sb tb φ) hup htr hmd hlo
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms
