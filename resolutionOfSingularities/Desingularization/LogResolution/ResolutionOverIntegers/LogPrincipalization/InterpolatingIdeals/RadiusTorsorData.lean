import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.InterpolatingIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RadiusTorsor
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : CubeTower B.F) (i : ℕ)

structure RadiusTorsorData (r₀ : ℕ) where
  K₂ : Type u
  [instFieldTorsorField : Field K₂]
  [instAlgebraScalars : Algebra k K₂]
  [instAlgebraBaseField : Algebra K K₂]
  [instAlgebraCubeField : Algebra (T.Kf (i+2)) K₂]
  [towB : IsScalarTower k K K₂]
  [towc : IsScalarTower k (T.Kf (i+2)) K₂]
  [towBc : IsScalarTower K (T.Kf (i+2)) K₂]
  X2 : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase B.F (i+3) K₂
  Tt : K₂
  rad : StablePrincipalization.IsRadiusTorsorVariable (T.X' (i+2)).F X2.F Tt r₀
  v_last : X2.v (Fin.last (i+2)) = Tt
  v_cast : ∀ l : Fin (i+2), X2.v l.castSucc = algebraMap (T.Kf (i+2)) K₂ ((T.X' (i+2)).v l)

attribute [instance] RadiusTorsorData.instFieldTorsorField RadiusTorsorData.instAlgebraScalars RadiusTorsorData.instAlgebraBaseField RadiusTorsorData.instAlgebraCubeField RadiusTorsorData.towB RadiusTorsorData.towc RadiusTorsorData.towBc

end
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction
