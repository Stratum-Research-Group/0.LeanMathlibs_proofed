import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeSliceGeometry
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeDescentConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CommonCentersOfLogBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

def IsTorsorBlowupOverLogRegular {j : ℕ} (F : EquivariantBoundaryVariety k K j) (W Vt : PointSpace k K) (Nn Dd : IdealSheaf k K) (r : ℕ) (T : K') (F' : EquivariantBoundaryVariety k K' (j + 1))
    (mp : IdealSheaf k K') : Prop :=
  F.IsBlowupModel W ∧ IsOpenSubspace Vt W ∧ Vt.Nonempty ∧ F.G.IsCoveredByHomogeneousCharts Vt ∧ (∀ R ∈ Vt, IsLogRegularPrincipal (pullback F.X F.π) R) ∧ 0 < r ∧
  RadiusTorsorHypotheses F Vt Nn Dd ∧ IsRadiusTorsorFrame F Vt Nn Dd r T F' ∧
  IsCoherentIdeal F'.X mp ∧ F'.G.IsHomogeneousIdeal F'.X mp ∧ (∀ R' ∈ F'.X, IsMonomialIdealAt F'.π mp R')

end

variable (k : Type u) [CommRing k]

def WeightIdealCoherentHomogeneous : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (W Vt : PointSpace k K) (Nn Dd : IdealSheaf k K)
  (r : ℕ) (T : K') (F' : EquivariantBoundaryVariety k K' (j + 1)) (mp : IdealSheaf k K'),
  IsTorsorBlowupOverLogRegular F W Vt Nn Dd r T F' mp → ∀ l : ℤ, IsCoherentIdeal (normalizedBlowup F'.X mp) (weightIdeal F'.G l) ∧ F'.G.IsHomogeneousIdeal (normalizedBlowup F'.X mp) (weightIdeal F'.G l)

def TubeLiftsToTorsor : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (W Vt : PointSpace k K) (Nn Dd : IdealSheaf k K)
  (r : ℕ) (T : K') (F' : EquivariantBoundaryVariety k K' (j + 1)) (mp : IdealSheaf k K'),
  IsTorsorBlowupOverLogRegular F W Vt Nn Dd r T F' mp → ∀ w ∈ F.tube Vt, ∃ w' ∈ F'.tube F'.X, w'.RestrictsTo w

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm
