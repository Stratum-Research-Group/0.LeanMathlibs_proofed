import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.DominatingIdealLevels
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StableBlowupDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RadiusTorsor
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace LogBlowupTower

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : CubeTower B.F) (i : ℕ)

structure RadiusTorsorFrame (r₀ : ℕ) where
  K₂ : Type u
  [instField : Field K₂]
  [instAlgebra : Algebra k K₂]
  [instAlgebraBaseField : Algebra K K₂]
  [instAlgebraCubeField : Algebra (T.Kf i) K₂]
  [towB : IsScalarTower k K K₂]
  [towc : IsScalarTower k (T.Kf i) K₂]
  [towBc : IsScalarTower K (T.Kf i) K₂]
  X2 : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase B.F (i+1) K₂
  Tt : K₂
  rad : StablePrincipalization.IsRadiusTorsorVariable (T.X' i).F X2.F Tt r₀
  v_last : X2.v (Fin.last i) = Tt
  v_cast : ∀ l : Fin i, X2.v l.castSucc = algebraMap (T.Kf i) K₂ ((T.X' i).v l)

attribute [instance] RadiusTorsorFrame.instField RadiusTorsorFrame.instAlgebra RadiusTorsorFrame.instAlgebraBaseField RadiusTorsorFrame.instAlgebraCubeField RadiusTorsorFrame.towB RadiusTorsorFrame.towc RadiusTorsorFrame.towBc

structure TowerLevel (K₂ : Type u) [Field K₂] [Algebra k K₂] (n : ℕ) where
  W0 : PointSpace k K₂
  W : Fin n → PointSpace k K₂
  Oc : Fin n → PointSpace k K₂

end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)

def IsRegularLogBlowupStep (W' W'' : PointSpace Λ K) (mm : IdealSheaf Λ K) : Prop :=
  IsCoherentIdeal W' mm ∧ F.G.IsHomogeneousIdeal W' mm ∧ (∀ R ∈ W', IsMonomialIdealAt (StablePrincipalization.frameBoundaryIdeal F) mm R) ∧ W'' = normalizedBlowup W' mm

end

end LogBlowupTower
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
