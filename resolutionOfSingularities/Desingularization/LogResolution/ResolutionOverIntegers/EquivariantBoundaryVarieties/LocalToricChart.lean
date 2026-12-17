import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogSettingStrata
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

noncomputable def monomial {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : K := ((∏ i, e i ^ a i : Kˣ) : K)

def IsToricChart (π : IdealSheaf k K) (A : Subalgebra k K) {r : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) : Prop :=
  IsNormalAffineChart A ∧ Q.FG ∧ (∀ a ∈ Q, monomial e a ∈ A) ∧
  ∀ R ∈ spec A, ∃ (C : LogCoordinates R (π R)) (φ : (Fin r → ℤ) →+ (Fin C.r → ℤ)), C.Q = Q.map φ ∧
    ∀ a, IsUnitIn R (monomial e a / monomial C.e (φ a))
end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart
