import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.RadiusTorsorData
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace BoundaryRegularOpen

section
variable {k K₂ : Type u} [CommRing k] [Field K₂] [Algebra k K₂]

def dominatingPrincipalLocus {j : ℕ} (F : EquivariantBoundaryVariety k K₂ j) (V0 : PointSpace k K₂) (sS m' sY : IdealSheaf k K₂) (Y : PointSpace k K₂) : PointSpace k K₂ :=
  {R | R ∈ normalizedBlowup (blowupLogRegularLocus F sS) m' ∧ (∃ R₀ ∈ V0, Dominates R R₀) ∧ IsPrincipalAt (pullback F.X sY) R ∧
    ∃ R₁ ∈ Y, Dominates R R₁}

variable (k)

def PrincipalPointDominatesCenter : Prop :=
  ∀ (K' : Type u) [Field K'] [Algebra k K'] (j : ℕ) (F : EquivariantBoundaryVariety k K' j) (J J' : IdealSheaf k K') (w : LocalSeminorm k K'),
    F.IsAdmissibleIdeal F.X J → F.IsAdmissibleIdeal F.X J' → w ∈ F.tube F.X →
    ∀ R ∈ normalizedBlowup F.X J', ∀ R₁ ∈ normalizedBlowup F.X J, IsPrincipalAt (pullback F.X J) R → w.IsCentredAt R → w.IsCentredAt R₁ → Dominates R R₁
end

end BoundaryRegularOpen
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction
