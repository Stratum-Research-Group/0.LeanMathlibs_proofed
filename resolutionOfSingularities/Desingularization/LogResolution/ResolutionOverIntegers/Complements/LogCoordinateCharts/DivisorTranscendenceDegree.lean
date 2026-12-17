import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.TranscendenceDegreeResidueField
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.DivisorStrictNormalCrossings
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TranscendenceDegree
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

theorem trdeg_residueField_eq_of_eq_localizationAt {Λ : Type u} [CommRing Λ] [IsDomain Λ] {L : Type u} [Field L] [Algebra Λ L]
    [FaithfulSMul Λ L] {K' : Type u} [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K'] (η : Subalgebra Λ L)
    (A : Subalgebra Λ L) (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (P : Ideal A) (hP : P.IsPrime) (hη : η = localizationAt A P)
    (ρ : η →ₐ[Λ] K') (hker : ∀ x : η, ρ x = 0 ↔ ¬ IsUnitIn η (x : L)) (hsurj : Function.Surjective ρ) (f : L)
    (hf0 : f ≠ 0) (hmax : nonUnitsIn η = spanIn η {f}) (n : ℕ) (htr : Algebra.trdeg Λ L = n + 1) :
    Algebra.trdeg Λ K' = n := by
  subst hη
  exact trdeg_residueField_eq_of_localizationAt A hA P hP ρ hker hsurj f hf0 hmax n htr

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TranscendenceDegree
