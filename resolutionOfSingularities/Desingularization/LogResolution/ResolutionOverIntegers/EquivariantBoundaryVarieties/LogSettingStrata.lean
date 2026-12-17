import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.KrullAndTubeAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.CommutativeAlgebra.StarSubdivisionDefs
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.CommutativeAlgebraAndCones.RationalCones
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def IsStratum (π : IdealSheaf k K) (R : Subalgebra k K) : Prop := IsLogRegular π R ∧ nonUnitsIn R ⊆ radicalIn R (nonUnitsIn R ∩ boundaryMonoid π R)

def IsBoundaryComponent (π : IdealSheaf k K) (ξ : Subalgebra k K) : Prop :=
  IsStratum π ξ ∧ ∃ g ∈ boundaryMonoid π ξ, ¬ IsUnitIn ξ g ∧ ∀ m ∈ boundaryMonoid π ξ, ∃ n : ℕ, IsUnitIn ξ (m / g ^ n)

noncomputable def ord (π : IdealSheaf k K) (ξ : Subalgebra k K) (x : K) : ℤ := by
  classical
  exact if h : ∃ n : ℤ, ∃ g ∈ boundaryMonoid π ξ, ¬ IsUnitIn ξ g ∧ (∀ m ∈ boundaryMonoid π ξ, ∃ n : ℕ, IsUnitIn ξ (m / g ^ n)) ∧
      IsUnitIn ξ (x / g ^ n) then h.choose else 0

def components (V : PointSpace k K) (π : IdealSheaf k K) (R : Subalgebra k K) : Set (Subalgebra k K) :=
  {ξ | ξ ∈ V ∧ R ≤ ξ ∧ IsBoundaryComponent π ξ}

noncomputable def tropicalization (V : PointSpace k K) (π : IdealSheaf k K) (R : Subalgebra k K) (m : K) : components V π R → ℤ := fun ξ => ord π ξ.1 m

noncomputable def monomialLattice (V : PointSpace k K) (π : IdealSheaf k K) (R : Subalgebra k K) : AddSubgroup (components V π R → ℤ) :=
  AddSubgroup.closure (tropicalization V π R '' boundaryMonoid π R)

noncomputable def weightedOrderSum (V : PointSpace k K) (π : IdealSheaf k K) (η : Subalgebra k K) (w : components V π η → ℚ) (m : K) : ℚ :=
  ∑ᶠ ξ : components V π η, w ξ * (ord π ξ.1 m : ℚ)

def starIdeal (V : PointSpace k K) (π : IdealSheaf k K) (η : Subalgebra k K) (w : components V π η → ℚ) (N : ℕ) : IdealSheaf k K :=
  fun R => spanIn R {m | m ∈ boundaryMonoid π R ∧ (R ≤ η → (N : ℚ) ≤ weightedOrderSum V π η w m)}

def strata (V : PointSpace k K) (π : IdealSheaf k K) : Set (Subalgebra k K) := {R | R ∈ V ∧ IsStratum π R}

def IsSimplicial (V : PointSpace k K) (π : IdealSheaf k K) (R : Subalgebra k K) : Prop := (monomialLattice V π R).FiniteIndex

def minNonSimplicialStrata (V : PointSpace k K) (π : IdealSheaf k K) : Set (Subalgebra k K) :=
  {η | η ∈ strata V π ∧ ¬ IsSimplicial V π η ∧ ∀ ρ ∈ strata V π, η ≤ ρ → ρ ≠ η → IsSimplicial V π ρ}

noncomputable def maxMultiplicity (V : PointSpace k K) (π : IdealSheaf k K) : ℕ := sSup ((fun R => (monomialLattice V π R).index) '' strata V π)

noncomputable def multiplicityMeasure (V : PointSpace k K) (π : IdealSheaf k K) : ℕ ×ₗ ℕ :=
  toLex (maxMultiplicity V π, (strata V π ∩ {R | (monomialLattice V π R).index = maxMultiplicity V π}).ncard)

def IsGoodLogSetting (X : PointSpace k K) (π₀ : IdealSheaf k K) (V : PointSpace k K) : Prop :=
  IsNormalVariety X ∧ IsCoherentIdeal X π₀ ∧ IsNormalVariety V ∧ LiesOver V X ∧ ((∀ R ∈ V, IsLogRegular (pullback X π₀) R) ∧
    (∃ p : ℕ, p.Prime ∧ ¬ IsUnit (p : k) ∧ ∀ R ∈ X, (p : K) ∈ π₀ R) ∧
    ∀ R ∈ V, IsPrincipalAt (pullback X π₀) R ∨ IsSncAt (pullback X π₀) R)
end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution
