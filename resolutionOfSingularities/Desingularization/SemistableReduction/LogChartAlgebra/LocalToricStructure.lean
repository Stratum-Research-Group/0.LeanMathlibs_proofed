import Desingularization.SemistableReduction.LogChartAlgebra.DvrPointsAndTubeTopology
import Desingularization.SemistableReduction.LogChartAlgebra.LogCharts
import Desingularization.CommutativeAlgebra.StarSubdivisionDefs
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def IsStratumPoint (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) : Prop := Desingularization.LogRegularModels.IsLogRegular π R ∧ Desingularization.LogRegularModels.nonUnits R ⊆ Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.nonUnits R ∩ Desingularization.LogRegularModels.monomials π R)

def IsBoundaryComponent (π : Desingularization.LogRegularModels.IdealSheaf k K) (ξ : Subalgebra k K) : Prop :=
  IsStratumPoint π ξ ∧ ∃ g ∈ Desingularization.LogRegularModels.monomials π ξ, ¬ Desingularization.LogRegularModels.IsUnitIn ξ g ∧ ∀ m ∈ Desingularization.LogRegularModels.monomials π ξ, ∃ n : ℕ, Desingularization.LogRegularModels.IsUnitIn ξ (m / g ^ n)

noncomputable def ord (π : Desingularization.LogRegularModels.IdealSheaf k K) (ξ : Subalgebra k K) (x : K) : ℤ := by
  classical
  exact if h : ∃ n : ℤ, ∃ g ∈ Desingularization.LogRegularModels.monomials π ξ, ¬ Desingularization.LogRegularModels.IsUnitIn ξ g ∧ (∀ m ∈ Desingularization.LogRegularModels.monomials π ξ, ∃ n : ℕ, Desingularization.LogRegularModels.IsUnitIn ξ (m / g ^ n)) ∧
      Desingularization.LogRegularModels.IsUnitIn ξ (x / g ^ n) then h.choose else 0

def components (V : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) : Set (Subalgebra k K) :=
  {ξ | ξ ∈ V ∧ R ≤ ξ ∧ IsBoundaryComponent π ξ}

noncomputable def tropicalization (V : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) (m : K) : components V π R → ℤ := fun ξ => ord π ξ.1 m

noncomputable def monomialLattice (V : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) : AddSubgroup (components V π R → ℤ) :=
  AddSubgroup.closure (tropicalization V π R '' Desingularization.LogRegularModels.monomials π R)

noncomputable def weightedOrderSum (V : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K) (η : Subalgebra k K) (w : components V π η → ℚ) (m : K) : ℚ :=
  ∑ᶠ ξ : components V π η, w ξ * (ord π ξ.1 m : ℚ)

def starIdeal (V : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K) (η : Subalgebra k K) (w : components V π η → ℚ) (N : ℕ) : Desingularization.LogRegularModels.IdealSheaf k K :=
  fun R => Desingularization.LogRegularModels.spanIn R {m | m ∈ Desingularization.LogRegularModels.monomials π R ∧ (R ≤ η → (N : ℚ) ≤ weightedOrderSum V π η w m)}

def IsGoodModelOver (X : Desingularization.LogRegularModels.Model k K) (π₀ : Desingularization.LogRegularModels.IdealSheaf k K) (V : Desingularization.LogRegularModels.Model k K) : Prop :=
  Desingularization.LogRegularModels.IsNormalVariety X ∧ Desingularization.LogRegularModels.IsCoherentIdeal X π₀ ∧ Desingularization.LogRegularModels.IsNormalVariety V ∧ LiesOver V X ∧ ∀ R ∈ V, Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback X π₀) R

def strata (V : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K) : Set (Subalgebra k K) := {R | R ∈ V ∧ IsStratumPoint π R}

def IsSimplicial (V : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) : Prop := (monomialLattice V π R).FiniteIndex

def minimalNonSimplicialStrata (V : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K) : Set (Subalgebra k K) :=
  {η | η ∈ strata V π ∧ ¬ IsSimplicial V π η ∧ ∀ ρ ∈ strata V π, η ≤ ρ → ρ ≠ η → IsSimplicial V π ρ}

noncomputable def maxMultiplicity (V : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K) : ℕ := sSup ((fun R => (monomialLattice V π R).index) '' strata V π)

noncomputable def multiplicityMeasure (V : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K) : ℕ ×ₗ ℕ :=
  toLex (maxMultiplicity V π, (strata V π ∩ {R | (monomialLattice V π R).index = maxMultiplicity V π}).ncard)
end

variable (k : Type u) [Field k]

structure LocalToricStructure : Prop where
  ordF : ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (ξ : Subalgebra k K), IsPoint ξ → IsBoundaryComponent π ξ →
    (∀ m ∈ Desingularization.LogRegularModels.monomials π ξ, ∀ m' ∈ Desingularization.LogRegularModels.monomials π ξ, ord π ξ (m * m') = ord π ξ m + ord π ξ m' ∧
      ord π ξ (m / m') = ord π ξ m - ord π ξ m' ∧ 0 ≤ ord π ξ m ∧ (ord π ξ m = 0 ↔ Desingularization.LogRegularModels.IsUnitIn ξ m)) ∧
    ∀ u, Desingularization.LogRegularModels.IsUnitIn ξ u → ∀ x, ord π ξ (u * x) = ord π ξ x
  fin : ∀ (K : Type u) [Field K] [Algebra k K] (X : Desingularization.LogRegularModels.Model k K) (π₀ : Desingularization.LogRegularModels.IdealSheaf k K) (V : Desingularization.LogRegularModels.Model k K), IsGoodModelOver X π₀ V →
    ∀ R ∈ V, (components V (Desingularization.LogRegularModels.pullback X π₀) R).Finite
  div : ∀ (K : Type u) [Field K] [Algebra k K] (X : Desingularization.LogRegularModels.Model k K) (π₀ : Desingularization.LogRegularModels.IdealSheaf k K) (V : Desingularization.LogRegularModels.Model k K), IsGoodModelOver X π₀ V →
    ∀ R ∈ V, ∀ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R, ∀ m' ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R,
      (m' / m ∈ R ↔ ∀ ξ ∈ components V (Desingularization.LogRegularModels.pullback X π₀) R, ord (Desingularization.LogRegularModels.pullback X π₀) ξ m ≤ ord (Desingularization.LogRegularModels.pullback X π₀) ξ m')
  gen : ∀ (K : Type u) [Field K] [Algebra k K] (X : Desingularization.LogRegularModels.Model k K) (π₀ : Desingularization.LogRegularModels.IdealSheaf k K) (V : Desingularization.LogRegularModels.Model k K), IsGoodModelOver X π₀ V →
    ∀ R ∈ V, ∀ R' ∈ V, R ≤ R' →
      (∃ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R, Desingularization.LogRegularModels.IsUnitIn R' m ∧ ∀ ξ ∈ components V (Desingularization.LogRegularModels.pullback X π₀) R, (R' ≤ ξ ↔ ord (Desingularization.LogRegularModels.pullback X π₀) ξ m = 0)) ∧
      ∀ m' ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R', ∃ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R, Desingularization.LogRegularModels.IsUnitIn R' (m' / m)
  face : ∀ (K : Type u) [Field K] [Algebra k K] (X : Desingularization.LogRegularModels.Model k K) (π₀ : Desingularization.LogRegularModels.IdealSheaf k K) (V : Desingularization.LogRegularModels.Model k K), IsGoodModelOver X π₀ V →
    ∀ R ∈ V, ∀ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R, ∃ η ∈ V, R ≤ η ∧ IsStratumPoint (Desingularization.LogRegularModels.pullback X π₀) η ∧ Desingularization.LogRegularModels.IsUnitIn η m ∧
      ∀ ξ ∈ components V (Desingularization.LogRegularModels.pullback X π₀) R, (η ≤ ξ ↔ ord (Desingularization.LogRegularModels.pullback X π₀) ξ m = 0)
  uniq : ∀ (K : Type u) [Field K] [Algebra k K] (X : Desingularization.LogRegularModels.Model k K) (π₀ : Desingularization.LogRegularModels.IdealSheaf k K) (V : Desingularization.LogRegularModels.Model k K), IsGoodModelOver X π₀ V →
    ∀ R ∈ V, ∀ η ∈ V, ∀ η' ∈ V, R ≤ η → R ≤ η' → IsStratumPoint (Desingularization.LogRegularModels.pullback X π₀) η → IsStratumPoint (Desingularization.LogRegularModels.pullback X π₀) η' →
      components V (Desingularization.LogRegularModels.pullback X π₀) η = components V (Desingularization.LogRegularModels.pullback X π₀) η' → η = η'
  strata : ∀ (K : Type u) [Field K] [Algebra k K] (X : Desingularization.LogRegularModels.Model k K) (π₀ : Desingularization.LogRegularModels.IdealSheaf k K) (V : Desingularization.LogRegularModels.Model k K), IsGoodModelOver X π₀ V →
    (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.strata V (Desingularization.LogRegularModels.pullback X π₀)).Finite
  snc : ∀ (K : Type u) [Field K] [Algebra k K] (X : Desingularization.LogRegularModels.Model k K) (π₀ : Desingularization.LogRegularModels.IdealSheaf k K) (V : Desingularization.LogRegularModels.Model k K), IsGoodModelOver X π₀ V →
    ∀ R ∈ V, (Desingularization.LogRegularModels.IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback X π₀) R ↔ monomialLattice V (Desingularization.LogRegularModels.pullback X π₀) R = ⊤)
  prim : ∀ (K : Type u) [Field K] [Algebra k K] (X : Desingularization.LogRegularModels.Model k K) (π₀ : Desingularization.LogRegularModels.IdealSheaf k K) (V : Desingularization.LogRegularModels.Model k K), IsGoodModelOver X π₀ V →
    ∀ R ∈ V, ∀ ξ : components V (Desingularization.LogRegularModels.pullback X π₀) R, ∃ l ∈ monomialLattice V (Desingularization.LogRegularModels.pullback X π₀) R, l ξ = 1
  isGoodModelOver_normalizedBlowup : ∀ (K : Type u) [Field K] [Algebra k K] (X : Desingularization.LogRegularModels.Model k K) (π₀ : Desingularization.LogRegularModels.IdealSheaf k K) (V : Desingularization.LogRegularModels.Model k K) (J : Desingularization.LogRegularModels.IdealSheaf k K),
    IsGoodModelOver X π₀ V → Desingularization.LogRegularModels.IsCoherentIdeal V J → (∀ R ∈ V, Desingularization.LogRegularModels.IsMonomialIdeal (Desingularization.LogRegularModels.pullback X π₀) J R) → IsGoodModelOver X π₀ (Desingularization.LogRegularModels.normalizedBlowup V J)

def RadicalOfFaceComplementIsPrime : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K), IsPoint R →
  ∀ (C : Desingularization.LogRegularModels.LogCoordinates R (π R)) (F : AddSubmonoid (Fin C.r → ℤ)), F ≤ C.Q → (∀ a ∈ C.Q, ∀ b ∈ C.Q, a + b ∈ F → a ∈ F) →
  ∃ η ∈ Desingularization.LogRegularModels.spec R, ∀ R' ∈ Desingularization.LogRegularModels.spec R, ((∀ a ∈ C.Q, a ∉ F → ¬ Desingularization.LogRegularModels.IsUnitIn R' (LogCharts.laurentMonomial C.e a)) ↔ R' ≤ η)

def StarSubdivisionCharts : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : Desingularization.LogRegularModels.Model k K) (π₀ : Desingularization.LogRegularModels.IdealSheaf k K) (V : Desingularization.LogRegularModels.Model k K),
  IsGoodModelOver X π₀ V → ∀ η ∈ V, IsStratumPoint (Desingularization.LogRegularModels.pullback X π₀) η → ∀ w : components V (Desingularization.LogRegularModels.pullback X π₀) η → ℚ, (∀ ξ, 0 < w ξ) →
  (∀ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) η, ∃ z : ℤ, weightedOrderSum V (Desingularization.LogRegularModels.pullback X π₀) η w m = z) → 2 ≤ (components V (Desingularization.LogRegularModels.pullback X π₀) η).ncard →
  ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, 0 < N → N₀ ∣ N →
    Desingularization.LogRegularModels.IsCoherentIdeal V (starIdeal V (Desingularization.LogRegularModels.pullback X π₀) η w N) ∧ (∀ R ∈ V, Desingularization.LogRegularModels.IsMonomialIdeal (Desingularization.LogRegularModels.pullback X π₀) (starIdeal V (Desingularization.LogRegularModels.pullback X π₀) η w N) R) ∧
    ∀ R ∈ V, R ≤ η → ∀ R' ∈ Desingularization.LogRegularModels.normalizedBlowup V (starIdeal V (Desingularization.LogRegularModels.pullback X π₀) η w N), Desingularization.LogRegularModels.Dominates R' R →
      Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback X π₀) R' ∧
      (∀ m' ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R', ∃ m₁ ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R, ∃ m₂ ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R, Desingularization.LogRegularModels.IsUnitIn R' (m' * m₂ / m₁)) ∧
      ∃ ρ ∈ V, R ≤ ρ ∧ R' ≤ ρ ∧ ¬ ρ ≤ η ∧ IsStratumPoint (Desingularization.LogRegularModels.pullback X π₀) ρ ∧
        ¬ (components V (Desingularization.LogRegularModels.pullback X π₀) η ⊆ components V (Desingularization.LogRegularModels.pullback X π₀) ρ) ∧
        ∃ (ξ' : Subalgebra k K) (c : ℕ), 0 < c ∧ ξ' ∉ V ∧
          components (Desingularization.LogRegularModels.normalizedBlowup V (starIdeal V (Desingularization.LogRegularModels.pullback X π₀) η w N)) (Desingularization.LogRegularModels.pullback X π₀) R' = insert ξ' (components V (Desingularization.LogRegularModels.pullback X π₀) ρ) ∧
          ∀ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R, (c : ℚ) * (ord (Desingularization.LogRegularModels.pullback X π₀) ξ' m : ℚ) = weightedOrderSum V (Desingularization.LogRegularModels.pullback X π₀) η w m

def LogBlowupTransitive : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : Desingularization.LogRegularModels.Model k K) (π₀ : Desingularization.LogRegularModels.IdealSheaf k K) (V V₁ V₂ : Desingularization.LogRegularModels.Model k K),
  IsGoodModelOver X π₀ V → IsLogBlowup (Desingularization.LogRegularModels.pullback X π₀) V V₁ → IsLogBlowup (Desingularization.LogRegularModels.pullback X π₀) V₁ V₂ → IsLogBlowup (Desingularization.LogRegularModels.pullback X π₀) V V₂

def StarSubdivisionRemovesMinimalNonSimplicial : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : Desingularization.LogRegularModels.Model k K) (π₀ : Desingularization.LogRegularModels.IdealSheaf k K) (V : Desingularization.LogRegularModels.Model k K),
  IsGoodModelOver X π₀ V → (minimalNonSimplicialStrata V (Desingularization.LogRegularModels.pullback X π₀)).Nonempty →
  ∃ J, Desingularization.LogRegularModels.IsCoherentIdeal V J ∧ (∀ R ∈ V, Desingularization.LogRegularModels.IsMonomialIdeal (Desingularization.LogRegularModels.pullback X π₀) J R) ∧ IsGoodModelOver X π₀ (Desingularization.LogRegularModels.normalizedBlowup V J) ∧
    minimalNonSimplicialStrata (Desingularization.LogRegularModels.normalizedBlowup V J) (Desingularization.LogRegularModels.pullback X π₀) ⊂ minimalNonSimplicialStrata V (Desingularization.LogRegularModels.pullback X π₀) ∧ ∀ R ∈ V, Desingularization.LogRegularModels.IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback X π₀) R → (1 : K) ∈ J R

def StarSubdivisionLowersMultiplicity : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : Desingularization.LogRegularModels.Model k K) (π₀ : Desingularization.LogRegularModels.IdealSheaf k K) (V : Desingularization.LogRegularModels.Model k K),
  IsGoodModelOver X π₀ V → (∀ R ∈ V, IsSimplicial V (Desingularization.LogRegularModels.pullback X π₀) R) → (∃ R ∈ V, ¬ Desingularization.LogRegularModels.IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback X π₀) R) →
  ∃ J, Desingularization.LogRegularModels.IsCoherentIdeal V J ∧ (∀ R ∈ V, Desingularization.LogRegularModels.IsMonomialIdeal (Desingularization.LogRegularModels.pullback X π₀) J R) ∧ IsGoodModelOver X π₀ (Desingularization.LogRegularModels.normalizedBlowup V J) ∧
    (∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup V J, IsSimplicial (Desingularization.LogRegularModels.normalizedBlowup V J) (Desingularization.LogRegularModels.pullback X π₀) R) ∧ multiplicityMeasure (Desingularization.LogRegularModels.normalizedBlowup V J) (Desingularization.LogRegularModels.pullback X π₀) < multiplicityMeasure V (Desingularization.LogRegularModels.pullback X π₀) ∧
    ∀ R ∈ V, Desingularization.LogRegularModels.IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback X π₀) R → (1 : K) ∈ J R

def ToricResolution : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : Desingularization.LogRegularModels.Model k K) (π₀ : Desingularization.LogRegularModels.IdealSheaf k K) (V : Desingularization.LogRegularModels.Model k K),
  IsGoodModelOver X π₀ V → ∃ V', IsLogBlowup (Desingularization.LogRegularModels.pullback X π₀) V V' ∧ (∀ R ∈ V', Desingularization.LogRegularModels.IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback X π₀) R) ∧
    ∀ R ∈ V, Desingularization.LogRegularModels.IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback X π₀) R → R ∈ V'

def ToricResolutionPrincipalizing : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : Desingularization.LogRegularModels.Model k K) (π₀ : Desingularization.LogRegularModels.IdealSheaf k K) (V : Desingularization.LogRegularModels.Model k K)
    (Js : List (Desingularization.LogRegularModels.IdealSheaf k K)), IsGoodModelOver X π₀ V → (∀ J ∈ Js, Desingularization.LogRegularModels.IsCoherentIdeal V J ∧ ∀ R ∈ V, Desingularization.LogRegularModels.IsMonomialIdeal (Desingularization.LogRegularModels.pullback X π₀) J R) →
  ∃ V', IsLogBlowup (Desingularization.LogRegularModels.pullback X π₀) V V' ∧ (∀ R ∈ V', Desingularization.LogRegularModels.IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback X π₀) R ∧ ∀ J ∈ Js, IsPrincipalAt (Desingularization.LogRegularModels.pullback V J) R) ∧
    ∀ R ∈ V, Desingularization.LogRegularModels.IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback X π₀) R → (∀ J ∈ Js, IsPrincipalAt J R) → R ∈ V'
end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution
