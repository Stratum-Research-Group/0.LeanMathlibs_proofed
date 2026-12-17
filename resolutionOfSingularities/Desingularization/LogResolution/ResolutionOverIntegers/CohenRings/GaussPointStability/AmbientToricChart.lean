import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantBlowupStability
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K']

def IsLaurentMonomial {p : ℕ} {π : IdealSheaf Λ K} {U : PointSpace Λ K} (c : ZariskiChart p π U) {l : ℕ} (v : Fin l → K') (χ : K') :
    Prop :=
  ∃ (a : Fin c.n → ℤ) (b : Fin l → ℤ), (∀ i, i ∉ c.C.xs → a i = 0) ∧
    χ = (∏ i, (algebraMap K K' ((c.xA i : c.A) : K)) ^ a i) * ∏ j, v j ^ b j

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
