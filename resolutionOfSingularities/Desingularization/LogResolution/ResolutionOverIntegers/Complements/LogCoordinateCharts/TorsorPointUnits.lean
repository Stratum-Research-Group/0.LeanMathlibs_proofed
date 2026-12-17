import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.GeneratorLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LocalizationAtGenerator
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Submodule
universe u
variable {Λ : Type u} [CommRing Λ]

theorem isUnitIn_div_iff {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {R : Subalgebra Λ K} {x u : K} (hx : x ∈ R)
    (hu : IsUnitIn R u) : IsUnitIn R (x / u) ↔ IsUnitIn R x := by
  constructor
  · intro h
    have := NormalAffineChart.IsUnitIn.mul h hu
    rwa [div_mul_cancel₀ _ hu.2.1] at this
  · intro h
    rw [div_eq_mul_inv]
    exact NormalAffineChart.IsUnitIn.mul h (NormalAffineChart.IsUnitIn.inv hu)

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LocalizationAtGenerator
