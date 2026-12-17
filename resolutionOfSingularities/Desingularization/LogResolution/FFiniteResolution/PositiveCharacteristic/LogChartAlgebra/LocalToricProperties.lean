import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.KrullAndValuativeTopologyProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogCharts
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.StarSubdivisionIndex
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def IsStratum (π : IdealSheaf k K) (R : Subalgebra k K) : Prop := IsLogRegular π R ∧ nonUnitsIn R ⊆ radicalIn R (nonUnitsIn R ∩ monomials π R)

def IsBoundaryComponent (π : IdealSheaf k K) (ξ : Subalgebra k K) : Prop :=
  IsStratum π ξ ∧ ∃ g ∈ monomials π ξ, ¬ IsUnitIn ξ g ∧ ∀ m ∈ monomials π ξ, ∃ n : ℕ, IsUnitIn ξ (m / g ^ n)

noncomputable def ord (π : IdealSheaf k K) (ξ : Subalgebra k K) (x : K) : ℤ := by
  classical
  exact if h : ∃ n : ℤ, ∃ g ∈ monomials π ξ, ¬ IsUnitIn ξ g ∧ (∀ m ∈ monomials π ξ, ∃ n : ℕ, IsUnitIn ξ (m / g ^ n)) ∧
      IsUnitIn ξ (x / g ^ n) then h.choose else 0

def components (V : BirationalSpace k K) (π : IdealSheaf k K) (R : Subalgebra k K) : Set (Subalgebra k K) :=
  {ξ | ξ ∈ V ∧ R ≤ ξ ∧ IsBoundaryComponent π ξ}

noncomputable def tropicalization (V : BirationalSpace k K) (π : IdealSheaf k K) (R : Subalgebra k K) (m : K) : components V π R → ℤ := fun ξ => ord π ξ.1 m

noncomputable def monomialLattice (V : BirationalSpace k K) (π : IdealSheaf k K) (R : Subalgebra k K) : AddSubgroup (components V π R → ℤ) :=
  AddSubgroup.closure (tropicalization V π R '' monomials π R)

noncomputable def weightedOrder (V : BirationalSpace k K) (π : IdealSheaf k K) (η : Subalgebra k K) (w : components V π η → ℚ) (m : K) : ℚ :=
  ∑ᶠ ξ : components V π η, w ξ * (ord π ξ.1 m : ℚ)

def starIdeal (V : BirationalSpace k K) (π : IdealSheaf k K) (η : Subalgebra k K) (w : components V π η → ℚ) (N : ℕ) : IdealSheaf k K :=
  fun R => spanIn R {m | m ∈ monomials π R ∧ (R ≤ η → (N : ℚ) ≤ weightedOrder V π η w m)}

def IsGoodOver (X : BirationalSpace k K) (π₀ : IdealSheaf k K) (V : BirationalSpace k K) : Prop :=
  IsNormalSeparatedVariety X ∧ IsCoherentIdeal X π₀ ∧ IsNormalSeparatedVariety V ∧ LiesOver V X ∧ ∀ R ∈ V, IsLogRegular (pullback X π₀) R

def strata (V : BirationalSpace k K) (π : IdealSheaf k K) : Set (Subalgebra k K) := {R | R ∈ V ∧ IsStratum π R}

def IsSimplicial (V : BirationalSpace k K) (π : IdealSheaf k K) (R : Subalgebra k K) : Prop := (monomialLattice V π R).FiniteIndex

def minimalNonSimplicialStrata (V : BirationalSpace k K) (π : IdealSheaf k K) : Set (Subalgebra k K) :=
  {η | η ∈ strata V π ∧ ¬ IsSimplicial V π η ∧ ∀ ρ ∈ strata V π, η ≤ ρ → ρ ≠ η → IsSimplicial V π ρ}

noncomputable def maxMultiplicity (V : BirationalSpace k K) (π : IdealSheaf k K) : ℕ := sSup ((fun R => (monomialLattice V π R).index) '' strata V π)

noncomputable def multiplicityMeasure (V : BirationalSpace k K) (π : IdealSheaf k K) : ℕ ×ₗ ℕ :=
  toLex (maxMultiplicity V π, (strata V π ∩ {R | (monomialLattice V π R).index = maxMultiplicity V π}).ncard)
end

variable (k : Type u) [Field k]

structure LocalToricProperties : Prop where
  ordF : ∀ (K : Type u) [Field K] [Algebra k K] (π : IdealSheaf k K) (ξ : Subalgebra k K), IsPoint ξ → IsBoundaryComponent π ξ →
    (∀ m ∈ monomials π ξ, ∀ m' ∈ monomials π ξ, ord π ξ (m * m') = ord π ξ m + ord π ξ m' ∧
      ord π ξ (m / m') = ord π ξ m - ord π ξ m' ∧ 0 ≤ ord π ξ m ∧ (ord π ξ m = 0 ↔ IsUnitIn ξ m)) ∧
    ∀ u, IsUnitIn ξ u → ∀ x, ord π ξ (u * x) = ord π ξ x
  fin : ∀ (K : Type u) [Field K] [Algebra k K] (X : BirationalSpace k K) (π₀ : IdealSheaf k K) (V : BirationalSpace k K), IsGoodOver X π₀ V →
    ∀ R ∈ V, (components V (pullback X π₀) R).Finite
  div : ∀ (K : Type u) [Field K] [Algebra k K] (X : BirationalSpace k K) (π₀ : IdealSheaf k K) (V : BirationalSpace k K), IsGoodOver X π₀ V →
    ∀ R ∈ V, ∀ m ∈ monomials (pullback X π₀) R, ∀ m' ∈ monomials (pullback X π₀) R,
      (m' / m ∈ R ↔ ∀ ξ ∈ components V (pullback X π₀) R, ord (pullback X π₀) ξ m ≤ ord (pullback X π₀) ξ m')
  gen : ∀ (K : Type u) [Field K] [Algebra k K] (X : BirationalSpace k K) (π₀ : IdealSheaf k K) (V : BirationalSpace k K), IsGoodOver X π₀ V →
    ∀ R ∈ V, ∀ R' ∈ V, R ≤ R' →
      (∃ m ∈ monomials (pullback X π₀) R, IsUnitIn R' m ∧ ∀ ξ ∈ components V (pullback X π₀) R, (R' ≤ ξ ↔ ord (pullback X π₀) ξ m = 0)) ∧
      ∀ m' ∈ monomials (pullback X π₀) R', ∃ m ∈ monomials (pullback X π₀) R, IsUnitIn R' (m' / m)
  face : ∀ (K : Type u) [Field K] [Algebra k K] (X : BirationalSpace k K) (π₀ : IdealSheaf k K) (V : BirationalSpace k K), IsGoodOver X π₀ V →
    ∀ R ∈ V, ∀ m ∈ monomials (pullback X π₀) R, ∃ η ∈ V, R ≤ η ∧ IsStratum (pullback X π₀) η ∧ IsUnitIn η m ∧
      ∀ ξ ∈ components V (pullback X π₀) R, (η ≤ ξ ↔ ord (pullback X π₀) ξ m = 0)
  uniq : ∀ (K : Type u) [Field K] [Algebra k K] (X : BirationalSpace k K) (π₀ : IdealSheaf k K) (V : BirationalSpace k K), IsGoodOver X π₀ V →
    ∀ R ∈ V, ∀ η ∈ V, ∀ η' ∈ V, R ≤ η → R ≤ η' → IsStratum (pullback X π₀) η → IsStratum (pullback X π₀) η' →
      components V (pullback X π₀) η = components V (pullback X π₀) η' → η = η'
  strata : ∀ (K : Type u) [Field K] [Algebra k K] (X : BirationalSpace k K) (π₀ : IdealSheaf k K) (V : BirationalSpace k K), IsGoodOver X π₀ V →
    (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.strata V (pullback X π₀)).Finite
  snc : ∀ (K : Type u) [Field K] [Algebra k K] (X : BirationalSpace k K) (π₀ : IdealSheaf k K) (V : BirationalSpace k K), IsGoodOver X π₀ V →
    ∀ R ∈ V, (IsSimpleNormalCrossingsAt (pullback X π₀) R ↔ monomialLattice V (pullback X π₀) R = ⊤)
  prim : ∀ (K : Type u) [Field K] [Algebra k K] (X : BirationalSpace k K) (π₀ : IdealSheaf k K) (V : BirationalSpace k K), IsGoodOver X π₀ V →
    ∀ R ∈ V, ∀ ξ : components V (pullback X π₀) R, ∃ l ∈ monomialLattice V (pullback X π₀) R, l ξ = 1
  isGoodOver_normalizedBlowup : ∀ (K : Type u) [Field K] [Algebra k K] (X : BirationalSpace k K) (π₀ : IdealSheaf k K) (V : BirationalSpace k K) (J : IdealSheaf k K),
    IsGoodOver X π₀ V → IsCoherentIdeal V J → (∀ R ∈ V, IsMonomialIdeal (pullback X π₀) J R) → IsGoodOver X π₀ (normalizedBlowup V J)

def FaceRadicalIsPrime : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : IdealSheaf k K) (R : Subalgebra k K), IsPoint R →
  ∀ (C : LogCoordinates R (π R)) (F : AddSubmonoid (Fin C.r → ℤ)), F ≤ C.Q → (∀ a ∈ C.Q, ∀ b ∈ C.Q, a + b ∈ F → a ∈ F) →
  ∃ η ∈ spec R, ∀ R' ∈ spec R, ((∀ a ∈ C.Q, a ∉ F → ¬ IsUnitIn R' (LogCharts.laurentMonomial C.e a)) ↔ R' ≤ η)

def StarSubdivisionCharts : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : BirationalSpace k K) (π₀ : IdealSheaf k K) (V : BirationalSpace k K),
  IsGoodOver X π₀ V → ∀ η ∈ V, IsStratum (pullback X π₀) η → ∀ w : components V (pullback X π₀) η → ℚ, (∀ ξ, 0 < w ξ) →
  (∀ m ∈ monomials (pullback X π₀) η, ∃ z : ℤ, weightedOrder V (pullback X π₀) η w m = z) → 2 ≤ (components V (pullback X π₀) η).ncard →
  ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, 0 < N → N₀ ∣ N →
    IsCoherentIdeal V (starIdeal V (pullback X π₀) η w N) ∧ (∀ R ∈ V, IsMonomialIdeal (pullback X π₀) (starIdeal V (pullback X π₀) η w N) R) ∧
    ∀ R ∈ V, R ≤ η → ∀ R' ∈ normalizedBlowup V (starIdeal V (pullback X π₀) η w N), Dominates R' R →
      IsLogRegular (pullback X π₀) R' ∧
      (∀ m' ∈ monomials (pullback X π₀) R', ∃ m₁ ∈ monomials (pullback X π₀) R, ∃ m₂ ∈ monomials (pullback X π₀) R, IsUnitIn R' (m' * m₂ / m₁)) ∧
      ∃ ρ ∈ V, R ≤ ρ ∧ R' ≤ ρ ∧ ¬ ρ ≤ η ∧ IsStratum (pullback X π₀) ρ ∧
        ¬ (components V (pullback X π₀) η ⊆ components V (pullback X π₀) ρ) ∧
        ∃ (ξ' : Subalgebra k K) (c : ℕ), 0 < c ∧ ξ' ∉ V ∧
          components (normalizedBlowup V (starIdeal V (pullback X π₀) η w N)) (pullback X π₀) R' = insert ξ' (components V (pullback X π₀) ρ) ∧
          ∀ m ∈ monomials (pullback X π₀) R, (c : ℚ) * (ord (pullback X π₀) ξ' m : ℚ) = weightedOrder V (pullback X π₀) η w m

def LogBlowupTransitive : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : BirationalSpace k K) (π₀ : IdealSheaf k K) (V V₁ V₂ : BirationalSpace k K),
  IsGoodOver X π₀ V → IsLogBlowup (pullback X π₀) V V₁ → IsLogBlowup (pullback X π₀) V₁ V₂ → IsLogBlowup (pullback X π₀) V V₂

def StarSubdivisionShrinksMinNonSimplicial : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : BirationalSpace k K) (π₀ : IdealSheaf k K) (V : BirationalSpace k K),
  IsGoodOver X π₀ V → (minimalNonSimplicialStrata V (pullback X π₀)).Nonempty →
  ∃ J, IsCoherentIdeal V J ∧ (∀ R ∈ V, IsMonomialIdeal (pullback X π₀) J R) ∧ IsGoodOver X π₀ (normalizedBlowup V J) ∧
    minimalNonSimplicialStrata (normalizedBlowup V J) (pullback X π₀) ⊂ minimalNonSimplicialStrata V (pullback X π₀) ∧ ∀ R ∈ V, IsSimpleNormalCrossingsAt (pullback X π₀) R → (1 : K) ∈ J R

def StarSubdivisionLowersMultiplicity : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : BirationalSpace k K) (π₀ : IdealSheaf k K) (V : BirationalSpace k K),
  IsGoodOver X π₀ V → (∀ R ∈ V, IsSimplicial V (pullback X π₀) R) → (∃ R ∈ V, ¬ IsSimpleNormalCrossingsAt (pullback X π₀) R) →
  ∃ J, IsCoherentIdeal V J ∧ (∀ R ∈ V, IsMonomialIdeal (pullback X π₀) J R) ∧ IsGoodOver X π₀ (normalizedBlowup V J) ∧
    (∀ R ∈ normalizedBlowup V J, IsSimplicial (normalizedBlowup V J) (pullback X π₀) R) ∧ multiplicityMeasure (normalizedBlowup V J) (pullback X π₀) < multiplicityMeasure V (pullback X π₀) ∧
    ∀ R ∈ V, IsSimpleNormalCrossingsAt (pullback X π₀) R → (1 : K) ∈ J R

def ToricResolution : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : BirationalSpace k K) (π₀ : IdealSheaf k K) (V : BirationalSpace k K),
  IsGoodOver X π₀ V → ∃ V', IsLogBlowup (pullback X π₀) V V' ∧ (∀ R ∈ V', IsSimpleNormalCrossingsAt (pullback X π₀) R) ∧
    ∀ R ∈ V, IsSimpleNormalCrossingsAt (pullback X π₀) R → R ∈ V'

def ToricResolutionPrincipalizing : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : BirationalSpace k K) (π₀ : IdealSheaf k K) (V : BirationalSpace k K)
    (Js : List (IdealSheaf k K)), IsGoodOver X π₀ V → (∀ J ∈ Js, IsCoherentIdeal V J ∧ ∀ R ∈ V, IsMonomialIdeal (pullback X π₀) J R) →
  ∃ V', IsLogBlowup (pullback X π₀) V V' ∧ (∀ R ∈ V', IsSimpleNormalCrossingsAt (pullback X π₀) R ∧ ∀ J ∈ Js, IsPrincipalAt (pullback V J) R) ∧
    ∀ R ∈ V, IsSimpleNormalCrossingsAt (pullback X π₀) R → (∀ J ∈ Js, IsPrincipalAt J R) → R ∈ V'
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
