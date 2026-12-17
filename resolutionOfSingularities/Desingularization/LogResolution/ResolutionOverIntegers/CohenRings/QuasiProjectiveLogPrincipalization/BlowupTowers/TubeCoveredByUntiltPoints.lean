import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.CenterOfLyingOver
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.MixedCharacteristicBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.AdmissibleIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantMoves
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization 
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
variable {κ : Type u} [Field κ] [CharP κ p] {m : ℕ} {t : Fin m → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses.tubeCoveredByUntiltPoints_of_boundaryContainsParameters (hV : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hOf : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.SeminormPointLiftsToUntiltPoint Λ t κ p) (hAC : MonicPolynomialsHaveRoots Vp)
    (hBoundedSeminormsArePullbacks : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks Vp κ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (hp : F.p = p) (hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F t) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TubeCoveredByUntiltPoints Vp t F := by
  intro w hw
  have hsub : ∀ R ∈ F.X, F.π R ⊆ R := fun R hR => (hI.at_pt (isOpenSubspace_self hV F.var) F.idl hR).1
  have hvp := Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.WittVectorExtension.toFun_prime_lt_one F hsub hw
  rw [hp] at hvp
  have ht : ∀ i, w.v (algebraMap Λ K (t i)) < 1 := by
    intro i
    obtain ⟨⟨-, -, R, hR, hc⟩, hlt⟩ := hw
    exact lt_of_le_of_lt (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.WittVectorExtension.toFun_le_idealNorm_of_mem F hsub hR hc (hsc R hR i)) hlt
  exact hOf K O Vp hAC hBoundedSeminormsArePullbacks j F hp w hw.1 hvp ht

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses
