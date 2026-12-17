import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.KrullAndTubeAxioms
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K]

def IsPositiveOrthant {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) : Prop := ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i

def LogCoordinates.boundaryEquation {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (i : Fin C.r) : K := (C.e i : K)

def monomial {r : ℕ} (x : Fin r → K) (a : Fin r → ℕ) : K := ∏ i, x i ^ a i

def IsUpperSet {r : ℕ} (E : Set (Fin r → ℕ)) : Prop := ∀ a ∈ E, ∀ b, a ≤ b → b ∈ E

def monomialIdeal (R : Subalgebra k K) {r : ℕ} (x : Fin r → K) (E : Set (Fin r → ℕ)) : Set K :=
  spanIn R {f | ∃ a ∈ E, f = monomial x a}

def exponentUpperSet (R : Subalgebra k K) {r : ℕ} (x : Fin r → K) (f : K) : Set (Fin r → ℕ) :=
  ⋂₀ {E | IsUpperSet E ∧ f ∈ monomialIdeal R x E}

def minimalElements {r : ℕ} (E : Set (Fin r → ℕ)) : Set (Fin r → ℕ) := {a | a ∈ E ∧ ∀ b ∈ E, b ≤ a → b = a}

def monomialHullInChart (R : Subalgebra k K) {r : ℕ} (x : Fin r → K) (I : Set K) : Set K :=
  spanIn R (⋃ f ∈ I, monomialIdeal R x (exponentUpperSet R x f))

open Classical in
noncomputable def monomialHull (π I : IdealSheaf k K) : IdealSheaf k K := fun R =>
  if h : ∃ C : LogCoordinates R (π R), IsPositiveOrthant C then monomialHullInChart R h.choose.boundaryEquation (I R) else (R : Set K)

def IsStrictNormalCrossingsPrincipal (π : IdealSheaf k K) (R : Subalgebra k K) : Prop := IsSncAt π R ∧ ∃ g, π R = spanIn R {g}

def IsLogRegularPrincipal (π : IdealSheaf k K) (R : Subalgebra k K) : Prop := IsLogRegular π R ∧ ∃ g, π R = spanIn R {g}

def boundaryStratumIdeal (R : Subalgebra k K) {r : ℕ} (x : Fin r → K) (S : Set (Fin r)) : Set K := spanIn R (x '' S)
end

variable (k : Type u) [CommRing k]

def IsRegularLocalRingOfSnc : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (π : IdealSheaf k K) (R : Subalgebra k K),
  IsChartPoint R → IsSncAt π R → IsRegularLocalRing R

def MonomialIdealIntersectColonPrime : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (π : IdealSheaf k K) (R : Subalgebra k K)
  (C : LogCoordinates R (π R)), IsChartPoint R → IsPositiveOrthant C →
  (∀ E E', IsUpperSet E → IsUpperSet E' → monomialIdeal R C.boundaryEquation E ∩ monomialIdeal R C.boundaryEquation E' = monomialIdeal R C.boundaryEquation (E ∩ E')) ∧
  (∀ E a, IsUpperSet E → {f | f ∈ R ∧ monomial C.boundaryEquation a * f ∈ monomialIdeal R C.boundaryEquation E} = monomialIdeal R C.boundaryEquation {b | b + a ∈ E}) ∧
  (∀ S : Set (Fin C.r), (1 : K) ∉ boundaryStratumIdeal R C.boundaryEquation S ∧
    ∀ f ∈ R, ∀ g ∈ R, f * g ∈ boundaryStratumIdeal R C.boundaryEquation S → f ∈ boundaryStratumIdeal R C.boundaryEquation S ∨ g ∈ boundaryStratumIdeal R C.boundaryEquation S)

def MonomialExpansionMinimalExponents : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (π : IdealSheaf k K) (R : Subalgebra k K)
  (C : LogCoordinates R (π R)), IsChartPoint R → IsPositiveOrthant C → ∀ f ∈ R, f ≠ 0 →
  IsUpperSet (exponentUpperSet R C.boundaryEquation f) ∧ f ∈ monomialIdeal R C.boundaryEquation (exponentUpperSet R C.boundaryEquation f) ∧ (minimalElements (exponentUpperSet R C.boundaryEquation f)).Finite ∧
  ∀ (s : Finset (Fin C.r → ℕ)) (c : (Fin C.r → ℕ) → K), (s : Set (Fin C.r → ℕ)) = minimalElements (exponentUpperSet R C.boundaryEquation f) →
    (∀ a ∈ s, c a ∈ R) → f = ∑ a ∈ s, monomial C.boundaryEquation a * c a → ∀ a ∈ s, c a ∉ boundaryStratumIdeal R C.boundaryEquation Set.univ

def MonomialHullIsCoherentMonomial : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j) W V I,
  F.IsBlowupModel W → IsOpenSubspace V W → (∀ R ∈ V, IsSncAt (pullback F.X F.π) R) → IsCoherentIdeal V I → IsCosupportedIn V I (pullback F.X F.π) →
  (∀ R ∈ V, ∀ C : LogCoordinates R (pullback F.X F.π R), IsPositiveOrthant C → monomialHull (pullback F.X F.π) I R = monomialHullInChart R C.boundaryEquation (I R)) ∧
  IsCoherentIdeal V (monomialHull (pullback F.X F.π) I) ∧ IsCosupportedIn V (monomialHull (pullback F.X F.π) I) (pullback F.X F.π) ∧
  (∀ R ∈ V, IsMonomialIdealAt (pullback F.X F.π) (monomialHull (pullback F.X F.π) I) R ∧ I R ⊆ monomialHull (pullback F.X F.π) I R) ∧
  (F.G.IsCoveredByHomogeneousCharts V → F.G.IsHomogeneousIdeal V I → F.G.IsHomogeneousIdeal V (monomialHull (pullback F.X F.π) I))

def ExtendByClosureMonomial : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j) W V V₀ m,
  F.IsBlowupModel W → IsOpenSubspace V W → IsOpenSubspace V₀ V → V₀.Nonempty → (∀ R ∈ V, IsSncAt (pullback F.X F.π) R) → IsCoherentIdeal V₀ m →
  (∀ R ∈ V₀, IsMonomialIdealAt (pullback F.X F.π) m R) → ∀ R ∈ V, IsMonomialIdealAt (pullback F.X F.π) (extendByClosure V₀ m) R

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
