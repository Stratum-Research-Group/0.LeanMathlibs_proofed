import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.GradingPieces
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.GermBaseInvariance
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.PullOfStableIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.BaseRestriction end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.BaseRestriction
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.GermAxiomClauses
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.BaseRestriction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms Set
open Classical
universe u

section
variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {eb nb : ℕ} (sb : Fin eb → k) (tb : Fin nb → k) (φ : k →+* k)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.GermAxiomClauses.grading_frame_succ_eq_gradUp (k : Type u) [CommRing k] [HasBoundaryVarietyAxioms k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {F₀ : EquivariantBoundaryVariety k K 0} (T : CubeTower F₀) (i : ℕ) :
    (T.X' (i+1)).F.G.pc = extendedGradingPiece (T.X' i).F.G (T.μ i) := by
  have := faithfulSMul_field T i
  obtain ⟨htr, hadj, -, -, -, hG, hμ⟩ := T.isCubeOf i
  obtain ⟨G'', hG''⟩ := HasBoundaryVarietyAxioms.cubeGrad (k := k) (T.Kf i) i (T.X' i).F.G (T.Kf (i+1)) (T.μ i) htr hadj
  have := piece_eq_of_le G'' (T.X' (i+1)).F.G (fun m => by rw [hG'']; exact extendedGradingPiece_le _ _ _ hG hμ m)
  rw [← this, hG'']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.GermAxiomClauses.isStable_pullback_inv : PullOfStableIsHomogeneous k p κ red sb tb φ := by
  intro hR K _ _ _ O _ _ _ V B T hV hB i a ha
  have := hasBoundaryVariety_of_frobeniusLiftBase hR
  have := faithfulSMul_field T i
  obtain ⟨htr, hadj, -, -, -, -, -⟩ := T.isCubeOf i
  have h := (HasBoundaryVarietyAxioms.cubeIdl (k := k) (T.Kf i) i (T.X' i).F 1 one_pos (T.Kf (i+1)) (T.μ i) (T.X' (i+1)).F.G htr hadj
    (grading_frame_succ_eq_gradUp k T i) a ha.1).2 ha.2.1
  rw [T.isCube i]; exact h
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.GermAxiomClauses
