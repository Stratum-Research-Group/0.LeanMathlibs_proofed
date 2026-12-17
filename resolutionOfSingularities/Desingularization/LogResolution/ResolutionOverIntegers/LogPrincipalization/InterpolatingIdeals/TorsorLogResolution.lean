import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.BoundaryRegularOpenConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace TorsorLogResolution

section
variable (k : Type u) [CommRing k]

def TubeCentredOnLogBlowup : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j)
    (W V : PointSpace k K) (mm : IdealSheaf k K), F.IsBlowupModel W → IsOpenSubspace V W → IsCoherentIdeal V mm →
    (∀ R ∈ V, IsMonomialIdealAt (pullback F.X F.π) mm R) → ∀ w ∈ F.tube V, w ∈ F.tube (normalizedBlowup V mm)

end

end TorsorLogResolution
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction
