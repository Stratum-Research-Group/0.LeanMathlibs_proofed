import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.DivisorData
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable (Λ : Type u) [CommRing Λ]

def RadiusTorsorLocallyLaurentOffBoundary : Prop := ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (K' : Type u) [Field K'] [Algebra K K']
  [Algebra Λ K'] [FaithfulSMul Λ K'] [IsScalarTower Λ K K'] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j) (r : ℕ) (T : K')
  (F' : EquivariantBoundaryVariety Λ K' (j + 1)), 0 < r → IsRadiusTorsorFrame F F.X F.π unitIdeal r T F' → RadiusTorsorHypotheses F F.X F.π unitIdeal →
  ∀ R' ∈ F'.X, (1 : K') ∈ F'.π R' →
    comapBase (K := K) R' ∈ F.X ∧ (1 : K) ∈ F.π (comapBase R') ∧
    IsLocalizationOf (Algebra.adjoin Λ (((mapToExtensionField (K' := K') (comapBase (K := K) R') : Subalgebra Λ K') : Set K') ∪ {T, T⁻¹})) R'

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
