import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.KrullAndTubeAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Slices
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

def levelIdeal {j : ℕ} (F : EquivariantBoundaryVariety k K j) (m : RationalPowerRatio F) (μ : K') : IdealSheaf k K' := fun R' =>
  spanIn R' ({f | ∃ b ∈ pullToExtension F.X (idealPow m.den.J m.num.D) R', f = μ ^ (m.num.D * m.den.D) * b} ∪
    pullToExtension F.X (idealPow m.num.J m.den.D) R')

def unitLocus {j : ℕ} (F : EquivariantBoundaryVariety k K j) (V : PointSpace k K') (m : RationalPowerRatio F) (μ : K') : PointSpace k K' :=
  {R' | R' ∈ V ∧ ∃ a b : K', pullToExtension F.X (idealPow m.num.J m.den.D) R' = spanIn R' {a} ∧
    pullToExtension F.X (idealPow m.den.J m.num.D) R' = spanIn R' {b} ∧ IsUnitIn R' (μ ^ (m.num.D * m.den.D) * b / a)}

end

variable (k : Type u) [CommRing k]

def ExistsCubeLiftWithNorm : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (c₀ : ℕ) (μ : K')
  (F' : EquivariantBoundaryVariety k K' (j + 1)), 0 < c₀ → IsCubeFrame F c₀ μ F' →
  ∀ w ∈ F.normSphere, ∀ t : ℝ, Real.exp (-(c₀ : ℝ)) ≤ t → t ≤ 1 → ∃ w' ∈ F'.normSphere, w'.RestrictsTo w ∧ w'.v μ = t

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Slices
