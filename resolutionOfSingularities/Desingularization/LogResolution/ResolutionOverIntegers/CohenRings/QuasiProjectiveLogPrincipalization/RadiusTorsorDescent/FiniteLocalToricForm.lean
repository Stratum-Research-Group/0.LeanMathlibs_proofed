import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.UniformNearnessOfLocalToricForm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.LocallyToricLogBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BaseChangedToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.UnitBallOfLogBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LocalToricForm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

def IsFiniteLocalToricForm (B₀ : Subalgebra Λ K) (G : Set K) (π' : IdealSheaf Λ K) (R' : Subalgebra Λ K) : Prop :=
  Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm.IsLocalToricForm B₀ G π' R' ∧
    ∃ S : Finset K, (↑S ⊆ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm.laurentMonomials G ∩ (R' : Set K)) ∧ IsLocalizationOfAdjoin B₀ ↑S R'

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LocalToricForm
