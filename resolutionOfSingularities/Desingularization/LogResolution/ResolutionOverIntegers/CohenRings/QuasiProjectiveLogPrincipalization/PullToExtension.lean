import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.PullToExtensionIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.TranscendentalTowerStep
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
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
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Set
open Classical
universe u

section
variable {k K : Type u} [CommRing k] [HasBoundaryVarietyAxioms k] [Field K] [Algebra k K]
  [FaithfulSMul k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {nb : ℕ} {tb : Fin nb → k} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.restrictToSubfield_mem_normSphere {i : ℕ} (hT : IsTranscendentalTowerStep T i) (w : CubeNormSphere T (i+1)) : restrictToSubfield w.1 ∈ (T.X' i).F.normSphere := by
  haveI := faithfulSMul_field T i
  have h := (HasBoundaryVarietyAxioms.cubeTube (k := k)) (T.Kf i) i (T.X' i).F 1 one_pos (T.Kf (i+1)) (T.μ i) hT.1 hT.2.1
    (T.X' (i+1)).F (T.isCube i) hT.2.2
  exact ((h.2 w.1 (restrictToSubfield w.1) (RationalIdeals.restrictsTo_restrictToSubfield w.1)).1 w.2).1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.idealNorm_pullToExtension_eq {i : ℕ} (hT : IsTranscendentalTowerStep T i) {J : IdealSheaf k (T.Kf i)} (hJ : IsCoherentIdeal (T.X' i).F.X J)
    (w : CubeNormSphere T (i+1)) : idealNorm (T.X' (i+1)).F.X (pullToExtension (T.X' i).F.X J) w.1 = idealNorm (T.X' i).F.X J (restrictToSubfield w.1) := by
  haveI := faithfulSMul_field T i
  haveI := faithfulSMul_field T (i+1)
  obtain ⟨R', hR', hc⟩ := exists_isCentredAt_of_mem_normSphere (T.X' (i+1)).F w.2
  exact idealNorm_pullToExtension_of_restrictsTo (HasBoundaryVarietyAxioms.base (k := k)) (HasBoundaryVarietyAxioms.var (k := k)) (HasBoundaryVarietyAxioms.valuation_point (k := k)) (T.X' i).F one_pos
    hT.1 hT.2.1 (T.X' (i+1)).F.var (T.isCube i) hJ hR' hc (RationalIdeals.restrictsTo_restrictToSubfield w.1)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.isCoherentIdeal_pullToExtension {i : ℕ} (hT : IsTranscendentalTowerStep T i) {J : IdealSheaf k (T.Kf i)} (hJ : IsCoherentIdeal (T.X' i).F.X J) :
    IsCoherentIdeal (T.X' (i+1)).F.X (pullToExtension (T.X' i).F.X J) := by
  haveI := faithfulSMul_field T i
  obtain ⟨G', hG'⟩ := (HasBoundaryVarietyAxioms.cubeGrad (k := k)) (T.Kf i) i (T.X' i).F.G (T.Kf (i+1)) (T.μ i) hT.1 hT.2.1
  rw [T.isCube i]
  exact ((HasBoundaryVarietyAxioms.cubeIdl (k := k)) (T.Kf i) i (T.X' i).F 1 one_pos (T.Kf (i+1)) (T.μ i) G' hT.1 hT.2.1
    hG' J hJ).1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.isCosupportedIn_pullToExtension {i : ℕ} (hT : IsTranscendentalTowerStep T i) {J : IdealSheaf k (T.Kf i)} (hJc : IsCosupportedIn (T.X' i).F.X J (T.X' i).F.π) :
    IsCosupportedIn (T.X' (i+1)).F.X (pullToExtension (T.X' i).F.X J) (T.X' (i+1)).F.π := by
  haveI := faithfulSMul_field T i
  intro R' hR'
  rw [hT.2.2 R' hR']
  exact boundaryIdeal_subset_radicalIn_pullToExtension (HasBoundaryVarietyAxioms.base (k := k)) (HasBoundaryVarietyAxioms.var (k := k)) (T.X' i).F one_pos hT.1 hT.2.1 hJc R'
    (T.isCube i ▸ hR')

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.continuous_restrictToSubfield {i : ℕ} (hT : IsTranscendentalTowerStep T i) :
    @Continuous (CubeNormSphere T (i+1)) (LocalSeminorm k (T.Kf i)) (CubeNormSphere.topology T (i+1)) (T.X' i).F.topology (fun w => restrictToSubfield w.1) := by
  letI : TopologicalSpace (CubeNormSphere T (i+1)) := CubeNormSphere.topology T (i+1)
  letI : TopologicalSpace (LocalSeminorm k (T.Kf i)) := (T.X' i).F.topology
  refine continuous_iInf_rng.2 (fun J => continuous_induced_rng.2 ?_)
  have e : (idealNorm (T.X' i).F.X J.1 ∘ fun w : CubeNormSphere T (i+1) => restrictToSubfield w.1) =
      fun w => idealNorm (T.X' (i+1)).F.X (pullToExtension (T.X' i).F.X J.1) w.1 :=
    funext fun w => (idealNorm_pullToExtension_eq hT J.2.1 w).symm
  rw [e]
  haveI := faithfulSMul_field T (i+1)
  letI : TopologicalSpace (LocalSeminorm k (T.Kf (i+1))) := (T.X' (i+1)).F.topology
  exact (continuous_idealNorm (T.X' (i+1)).F (isCoherentIdeal_pullToExtension hT J.2.1) (isCosupportedIn_pullToExtension hT J.2.2)).comp continuous_subtype_val
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms
