import Foliation.CodimOne.Local.SlicingStatements

universe u

namespace Foliation.CodimOne.Local

open IsLocalRing

def AlgebraicClosureInPowerSeriesIsHenselization : Prop :=
  ∀ (k κ R : Type u) [Field k] [CharZero k] [Field κ] [Algebra k κ] [CommRing R] [IsDomain R] [Algebra k R]
    (V : Type) [Fintype V] (d : ℕ) (f : R →ₐ[k] MvPowerSeries V κ) (z : V → MvPowerSeries V κ)
    (t : Fin d → MvPowerSeries V κ),
    Algebra.trdeg k R = ((Fintype.card V + d : ℕ) : Cardinal) →
    (∀ v, z v ∈ powerSeriesMaximalIdeal V κ) → Ideal.span (Set.range z) = powerSeriesMaximalIdeal V κ →
    AlgebraicIndependent k (fun j => MvPowerSeries.constantCoeff (t j)) →
    FiniteDimensional (IntermediateField.adjoin k (Set.range fun j => MvPowerSeries.constantCoeff (t j))) κ →
    (∀ v, ∃ P : Polynomial R, P.map (f : R →+* MvPowerSeries V κ) ≠ 0 ∧
      (P.map (f : R →+* MvPowerSeries V κ)).eval (z v) = 0) →
    (∀ j, ∃ P : Polynomial R, P.map (f : R →+* MvPowerSeries V κ) ≠ 0 ∧
      (P.map (f : R →+* MvPowerSeries V κ)).eval (t j) = 0) →
    Function.Injective f ∧
    ∃ R' : Subalgebra k (MvPowerSeries V κ),
      (∀ g, g ∈ R' ↔ IsAlgebraic (Algebra.adjoin k (Set.range t ∪ Set.range z)) g) ∧
      (∀ x, f x ∈ R') ∧
      (∃ (κt : Type u) (_ : Field κt) (_ : Algebra k κt) (_ : Algebra κt R') (_ : IsScalarTower k κt R')
          (tt : Fin d → κt) (y : V → R'),
        (∀ j, ((algebraMap κt R' (tt j) : R') : MvPowerSeries V κ) = t j) ∧
        (∀ v, ((y v : R') : MvPowerSeries V κ) = z v) ∧
        AlgebraicIndependent k tt ∧ FiniteDimensional (IntermediateField.adjoin k (Set.range tt)) κt ∧
        Statement.IsHenselizationAtOrigin κt R' y) ∧
      (∀ (g : MvPowerSeries V κ) (N : ℕ), ∃ r ∈ R', g - r ∈ powerSeriesMaximalIdeal V κ ^ N) ∧
      (∀ r : R', ¬ IsUnit r → (r : MvPowerSeries V κ) ∈ powerSeriesMaximalIdeal V κ) ∧
      (∀ g a b : MvPowerSeries V κ, a ∈ R' → b ∈ R' → b ≠ 0 → b * g = a → g ∈ R') ∧
      ∀ r ∈ R', ∃ P : Polynomial R, P.map (f : R →+* MvPowerSeries V κ) ≠ 0 ∧
        (P.map (f : R →+* MvPowerSeries V κ)).eval r = 0

end Foliation.CodimOne.Local
