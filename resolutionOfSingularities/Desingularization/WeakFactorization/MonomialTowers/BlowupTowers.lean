import Desingularization.WeakFactorization.ModelsAndZigzags
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers
open Desingularization.SemistableReduction.BallPresentations

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

structure SncSpace (X : _root_.Desingularization.LogRegularModels.Model k K) (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K) : Prop where
  is_variety : _root_.Desingularization.LogRegularModels.IsNormalVariety X
  is_ideal : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X π
  principal : ∀ R ∈ X, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt π R
  snc : ∀ R ∈ X, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings π R

def sumIdeal {m : ℕ} (J : Fin m → _root_.Desingularization.LogRegularModels.IdealSheaf k K) : _root_.Desingularization.LogRegularModels.IdealSheaf k K := fun R => _root_.Desingularization.LogRegularModels.spanIn R (⋃ t, J t R)

def monomial {R : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (a : Fin C.r → ℕ) : K :=
  ∏ i, ((C.e i : Kˣ) : K) ^ (a i)

def SncCoordinates {R : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) : Prop := ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i

structure LogMonomialPresentation (π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) where
  coordinates : _root_.Desingularization.LogRegularModels.LogCoordinates R (π R)
  snc : SncCoordinates coordinates
  coefficient' : ℕ
  unit : Fin coefficient' → Fin coordinates.c
  unit_injective : Function.Injective unit
  initialSize : Set (Fin coordinates.r → ℕ)
  size : Fin coefficient' → Set (Fin coordinates.r → ℕ)
  presentation_eq : II R = _root_.Desingularization.LogRegularModels.spanIn R (monomial coordinates '' initialSize ∪ ⋃ j, (fun a => monomial coordinates a * coordinates.y (unit j)) '' size j)
  nondegenerate : (initialSize ∪ ⋃ j, size j).Nonempty

def IsLogMonomial (π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (X : _root_.Desingularization.LogRegularModels.Model k K) : Prop := ∀ R ∈ X, Nonempty (LogMonomialPresentation π II R)

def monomialHull (π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K) : _root_.Desingularization.LogRegularModels.IdealSheaf k K :=
  fun R => ⋂ S ∈ {S : Set K | S ⊆ _root_.Desingularization.LogRegularModels.monomials π R ∧ II R ⊆ _root_.Desingularization.LogRegularModels.spanIn R S}, _root_.Desingularization.LogRegularModels.spanIn R S

def CoordinatesFor (π II C : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) : Prop :=
  ∀ P : LogMonomialPresentation π II R,
    (∃ i i', i ≠ i' ∧ C R = _root_.Desingularization.LogRegularModels.spanIn R {((P.coordinates.e i : Kˣ) : K), ((P.coordinates.e i' : Kˣ) : K)}) ∨
    ((C R = _root_.Desingularization.LogRegularModels.spanIn R ((fun j => P.coordinates.y (P.unit j)) '' {j | _root_.Desingularization.LogRegularModels.spanIn R (monomial P.coordinates '' P.size j) = monomialHull π II R}) ∨
      ∃ i, C R = _root_.Desingularization.LogRegularModels.spanIn R (insert ((P.coordinates.e i : Kˣ) : K)
        ((fun j => P.coordinates.y (P.unit j)) '' {j | _root_.Desingularization.LogRegularModels.spanIn R (monomial P.coordinates '' P.size j) = monomialHull π II R}))) ∧
     II R ⊆ Desingularization.SemistableReduction.BallPresentations.mulIdeal C (monomialHull π II) R)

def CoordinatesFor' (π II C : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) : Prop :=
  ∀ P : LogMonomialPresentation π II R,
    (∃ i i', i ≠ i' ∧ C R = _root_.Desingularization.LogRegularModels.spanIn R {((P.coordinates.e i : Kˣ) : K), ((P.coordinates.e i' : Kˣ) : K)}) ∨
    ((C R = _root_.Desingularization.LogRegularModels.spanIn R ((fun j => P.coordinates.y (P.unit j)) '' {j | _root_.Desingularization.LogRegularModels.spanIn R (monomial P.coordinates '' P.size j) = monomialHull π II R}) ∨
      ∃ i, C R = _root_.Desingularization.LogRegularModels.spanIn R (insert ((P.coordinates.e i : Kˣ) : K)
        ((fun j => P.coordinates.y (P.unit j)) '' {j | _root_.Desingularization.LogRegularModels.spanIn R (monomial P.coordinates '' P.size j) = monomialHull π II R}))) ∧
     II R ⊆ Desingularization.SemistableReduction.BallPresentations.mulIdeal C (monomialHull π II) R ∧ Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (monomialHull π II) R)

def BoundaryCenter (π C : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) : Prop :=
  ∀ (C0 : _root_.Desingularization.LogRegularModels.LogCoordinates R (π R)), SncCoordinates C0 → ∃ i i', i ≠ i' ∧
    C R = _root_.Desingularization.LogRegularModels.spanIn R {((C0.e i : Kˣ) : K), ((C0.e i' : Kˣ) : K)}

def OrderAtLeast (π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) (n : ℕ) : Prop :=
  ∀ P : LogMonomialPresentation π II R, n ≤ Fintype.card {j : Fin P.coefficient' // _root_.Desingularization.LogRegularModels.spanIn R (monomial P.coordinates '' P.size j) = monomialHull π II R}

structure BlowupTower (X : _root_.Desingularization.LogRegularModels.Model k K) (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K) where
  length : ℕ
  spaces : Fin (length + 1) → _root_.Desingularization.LogRegularModels.Model k K
  divisors : Fin (length + 1) → _root_.Desingularization.LogRegularModels.IdealSheaf k K
  centers : Fin length → _root_.Desingularization.LogRegularModels.IdealSheaf k K
  space_zero : spaces 0 = X
  divisor_zero : divisors 0 = π
  blowup : ∀ i : Fin length, spaces i.succ = _root_.Desingularization.LogRegularModels.normalizedBlowup (spaces i.castSucc) (centers i)
  boundary : ∀ i : Fin length, divisors i.succ = _root_.Desingularization.LogRegularModels.pullback (spaces i.castSucc) (Desingularization.SemistableReduction.BallPresentations.mulIdeal (divisors i.castSucc) (centers i))
  permissible : ∀ i : Fin length, IsPermissibleCenter (spaces i.castSucc) (divisors i.castSucc) (centers i)

def BlowupTower.last {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : BlowupTower X π) : _root_.Desingularization.LogRegularModels.Model k K := T.spaces (Fin.last T.length)
def BlowupTower.lastDivisor {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : BlowupTower X π) : _root_.Desingularization.LogRegularModels.IdealSheaf k K := T.divisors (Fin.last T.length)

def BlowupTower.CentersOffIdeal {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : BlowupTower X π) (II : _root_.Desingularization.LogRegularModels.IdealSheaf k K) : Prop :=
  ∀ i : Fin T.length, Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem (T.spaces i.castSucc) (Desingularization.SemistableReduction.BallPresentations.mulIdeal (T.divisors i.castSucc) (_root_.Desingularization.LogRegularModels.pullback X II)) (T.centers i)

def BlowupTower.Coordinates {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : BlowupTower X π) (II : _root_.Desingularization.LogRegularModels.IdealSheaf k K) : Prop :=
  ∀ i : Fin T.length, ∀ R ∈ T.spaces i.castSucc, (1 : K) ∉ T.centers i R → CoordinatesFor (T.divisors i.castSucc) (_root_.Desingularization.LogRegularModels.pullback X II) (T.centers i) R

def BlowupTower.Coordinates' {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : BlowupTower X π) (II : _root_.Desingularization.LogRegularModels.IdealSheaf k K) : Prop :=
  ∀ i : Fin T.length, ∀ R ∈ T.spaces i.castSucc, (1 : K) ∉ T.centers i R → CoordinatesFor' (T.divisors i.castSucc) (_root_.Desingularization.LogRegularModels.pullback X II) (T.centers i) R

def BlowupTower.ConditionAlpha {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : BlowupTower X π) : Prop :=
  ∀ i : Fin T.length, ∀ R ∈ T.spaces i.castSucc, (1 : K) ∉ T.centers i R → BoundaryCenter (T.divisors i.castSucc) (T.centers i) R

end

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def PermissibleBlowup : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π C : _root_.Desingularization.LogRegularModels.IdealSheaf k K),
  SncSpace X π → IsPermissibleCenter X π C → SncSpace (_root_.Desingularization.LogRegularModels.normalizedBlowup X C) (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) ∧
    (∀ R ∈ X, (1 : K) ∈ C R → R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X C ∧ ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X C, _root_.Desingularization.LogRegularModels.Dominates R' R → R' = R)

def CoordinateChart : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π C : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (R R' : Subalgebra k K)
  (Cd : _root_.Desingularization.LogRegularModels.LogCoordinates R (π R)) (S : Finset (Fin Cd.r)) (T : Finset (Fin Cd.c)),
  SncSpace X π → IsPermissibleCenter X π C → R ∈ X → SncCoordinates Cd → (S : Set (Fin Cd.r)).Nonempty ∨ (T : Set (Fin Cd.c)).Nonempty →
  C R = _root_.Desingularization.LogRegularModels.spanIn R ((fun i => ((Cd.e i : Kˣ) : K)) '' (S : Set (Fin Cd.r)) ∪ Cd.y '' (T : Set (Fin Cd.c))) →
  R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X C → _root_.Desingularization.LogRegularModels.Dominates R' R →
  ∃ (Cd' : _root_.Desingularization.LogRegularModels.LogCoordinates R' (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C) R')) (g : K) (i₀ : Fin Cd'.r) (ζ : K)
    (fe : Fin Cd.r → Option (Fin Cd'.r)) (fy : Fin Cd.c → Option (Fin Cd'.r ⊕ Fin Cd'.c))
    (ue : Fin Cd.r → K) (uy : Fin Cd.c → K),
    SncCoordinates Cd' ∧ C R' = _root_.Desingularization.LogRegularModels.spanIn R' {g} ∧ _root_.Desingularization.LogRegularModels.IsUnitIn R' ζ ∧ g = ζ * ((Cd'.e i₀ : Kˣ) : K) ∧
    (∀ i, _root_.Desingularization.LogRegularModels.IsUnitIn R' (ue i)) ∧ (∀ t, _root_.Desingularization.LogRegularModels.IsUnitIn R' (uy t)) ∧
    (∀ i, ((Cd.e i : Kˣ) : K) = (if i ∈ S then g else 1) * ue i *
      (match fe i with | none => 1 | some i' => ((Cd'.e i' : Kˣ) : K))) ∧
    (∀ t, Cd.y t = (if t ∈ T then g else 1) * uy t *
      (match fy t with | none => 1 | some (Sum.inl i') => ((Cd'.e i' : Kˣ) : K) | some (Sum.inr t') => Cd'.y t')) ∧
    (∀ i, i ∉ S → fe i ≠ none) ∧ (∀ t, t ∉ T → ∀ i', fy t ≠ some (Sum.inl i')) ∧
    (∀ i, fe i ≠ some i₀) ∧ (∀ t, fy t ≠ some (Sum.inl i₀)) ∧
    (∀ i j, fe i = fe j → fe i ≠ none → i = j) ∧ (∀ t s, fy t = fy s → fy t ≠ none → t = s) ∧
    (∀ i t i', fe i = some i' → fy t ≠ some (Sum.inl i'))

def CoordinateChart' : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π C : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (R R' : Subalgebra k K)
  (Cd : _root_.Desingularization.LogRegularModels.LogCoordinates R (π R)) (S : Finset (Fin Cd.r)) (T : Finset (Fin Cd.c)),
  SncSpace X π → IsPermissibleCenter X π C → R ∈ X → SncCoordinates Cd → (S : Set (Fin Cd.r)).Nonempty ∨ (T : Set (Fin Cd.c)).Nonempty →
  C R = _root_.Desingularization.LogRegularModels.spanIn R ((fun i => ((Cd.e i : Kˣ) : K)) '' (S : Set (Fin Cd.r)) ∪ Cd.y '' (T : Set (Fin Cd.c))) →
  R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X C → _root_.Desingularization.LogRegularModels.Dominates R' R →
  ∃ (Cd' : _root_.Desingularization.LogRegularModels.LogCoordinates R' (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C) R')) (g : K) (i₀ : Fin Cd'.r) (ζ : K)
    (fe : Fin Cd.r → Option (Fin Cd'.r)) (fy : Fin Cd.c → Option (Fin Cd'.r ⊕ Fin Cd'.c))
    (ue : Fin Cd.r → K) (uy : Fin Cd.c → K),
    SncCoordinates Cd' ∧ _root_.Desingularization.LogRegularModels.pullback X C R' = _root_.Desingularization.LogRegularModels.spanIn R' {g} ∧ _root_.Desingularization.LogRegularModels.IsUnitIn R' ζ ∧ g = ζ * ((Cd'.e i₀ : Kˣ) : K) ∧
    (∀ i, _root_.Desingularization.LogRegularModels.IsUnitIn R' (ue i)) ∧ (∀ t, _root_.Desingularization.LogRegularModels.IsUnitIn R' (uy t)) ∧
    (∀ i, ((Cd.e i : Kˣ) : K) = (if i ∈ S then g else 1) * ue i *
      (match fe i with | none => 1 | some i' => ((Cd'.e i' : Kˣ) : K))) ∧
    (∀ t, Cd.y t = (if t ∈ T then g else 1) * uy t *
      (match fy t with | none => 1 | some (Sum.inl i') => ((Cd'.e i' : Kˣ) : K) | some (Sum.inr t') => Cd'.y t')) ∧
    (∀ i, i ∉ S → fe i ≠ none) ∧ (∀ t i', fy t ≠ some (Sum.inl i')) ∧
    (∀ i' : Fin Cd'.r, i' = i₀ ∨ ∃ i, fe i = some i') ∧
    (∀ i, fe i ≠ some i₀) ∧ (∀ t, fy t ≠ some (Sum.inl i₀)) ∧
    (∀ i j, fe i = fe j → fe i ≠ none → i = j) ∧ (∀ t s, fy t = fy s → fy t ≠ none → t = s) ∧
    (∀ i t i', fe i = some i' → fy t ≠ some (Sum.inl i'))

def LogMonomialPersists : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π C II : _root_.Desingularization.LogRegularModels.IdealSheaf k K),
  SncSpace X π → IsPermissibleCenter X π C → _root_.Desingularization.LogRegularModels.IsCoherentIdeal X II → IsLogMonomial π II X →
  (∀ R ∈ X, (1 : K) ∉ C R → ∃ P : LogMonomialPresentation π II R, ∃ (S : Finset (Fin P.coordinates.r)) (T : Finset (Fin P.coefficient')),
    C R = _root_.Desingularization.LogRegularModels.spanIn R ((fun i => ((P.coordinates.e i : Kˣ) : K)) '' (S : Set (Fin P.coordinates.r)) ∪
      (fun j => P.coordinates.y (P.unit j)) '' (T : Set (Fin P.coefficient')))) →
  IsLogMonomial (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) (_root_.Desingularization.LogRegularModels.normalizedBlowup X C)

def MonomialSum : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (m : ℕ) (J : Fin m → _root_.Desingularization.LogRegularModels.IdealSheaf k K),
  SncSpace X π → (∀ t, _root_.Desingularization.LogRegularModels.IsCoherentIdeal X (J t)) → (∀ t, ∀ R ∈ X, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (J t) R ∧ _root_.Desingularization.LogRegularModels.IsMonomialIdeal π (J t) R) →
  ∃ T : BlowupTower X π, T.ConditionAlpha ∧ (∀ i : Fin T.length, Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem (T.spaces i.castSucc) (T.divisors i.castSucc) (T.centers i)) ∧
    ∀ R ∈ T.last, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback X (sumIdeal J)) R ∧ _root_.Desingularization.LogRegularModels.IsMonomialIdeal T.lastDivisor (_root_.Desingularization.LogRegularModels.pullback X (sumIdeal J)) R

def LogPrincipalMonomial : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K),
  SncSpace X π → _root_.Desingularization.LogRegularModels.IsCoherentIdeal X II → IsLogMonomial π II X →
  ∃ T : BlowupTower X π, T.ConditionAlpha ∧ (∀ i : Fin T.length, Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem (T.spaces i.castSucc) (T.divisors i.castSucc) (T.centers i)) ∧
    ∀ R ∈ T.last, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (monomialHull T.lastDivisor (_root_.Desingularization.LogRegularModels.pullback X II)) R

def LogMonomialRound' : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ρ₀ : ℕ),
  SncSpace X π → _root_.Desingularization.LogRegularModels.IsCoherentIdeal X II → IsLogMonomial π II X → (∀ R ∈ X, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (monomialHull π II) R) →
  (∀ R ∈ X, II R ≠ monomialHull π II R → OrderAtLeast π II R ρ₀) →
  ∃ T : BlowupTower X π, T.CentersOffIdeal II ∧ T.Coordinates' II ∧ (∀ R ∈ T.last, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (monomialHull T.lastDivisor (_root_.Desingularization.LogRegularModels.pullback X II)) R) ∧
    ∀ R ∈ T.last, _root_.Desingularization.LogRegularModels.pullback X II R ≠ monomialHull T.lastDivisor (_root_.Desingularization.LogRegularModels.pullback X II) R → OrderAtLeast T.lastDivisor (_root_.Desingularization.LogRegularModels.pullback X II) R (ρ₀ + 1)

def OrderBound : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K)
  (n : ℕ), SncSpace X π → IsLogMonomial π II X → R ∈ X → II R ≠ monomialHull π II R → OrderAtLeast π II R n → (n : Cardinal) ≤ Algebra.trdeg k K

def TowerConcatenation : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (T : BlowupTower X π)
  (T' : BlowupTower T.last T.lastDivisor), SncSpace X π →
  ∃ T'' : BlowupTower X π, T''.last = T'.last ∧ T''.lastDivisor = T'.lastDivisor ∧
    (∀ i : Fin T''.length, (∃ j : Fin T.length, T''.spaces i.castSucc = T.spaces j.castSucc ∧ T''.divisors i.castSucc = T.divisors j.castSucc ∧
        T''.centers i = T.centers j) ∨
      (∃ j : Fin T'.length, T''.spaces i.castSucc = T'.spaces j.castSucc ∧ T''.divisors i.castSucc = T'.divisors j.castSucc ∧
        T''.centers i = T'.centers j)) ∧
    ∀ II : _root_.Desingularization.LogRegularModels.IdealSheaf k K, ∀ j, ∀ R ∈ T'.spaces j, _root_.Desingularization.LogRegularModels.pullback T.last (_root_.Desingularization.LogRegularModels.pullback X II) R = _root_.Desingularization.LogRegularModels.pullback X II R

def MonomializationTower : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K),
  SncSpace X π → _root_.Desingularization.LogRegularModels.IsCoherentIdeal X II → IsLogMonomial π II X →
  ∃ T : BlowupTower X π, T.CentersOffIdeal II ∧ T.Coordinates II ∧ (∀ R ∈ T.last, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback X II) R ∧ _root_.Desingularization.LogRegularModels.IsMonomialIdeal T.lastDivisor (_root_.Desingularization.LogRegularModels.pullback X II) R)

def MonomializationTower' : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K),
  SncSpace X π → _root_.Desingularization.LogRegularModels.IsCoherentIdeal X II → IsLogMonomial π II X →
  ∃ T : BlowupTower X π, T.CentersOffIdeal II ∧ T.Coordinates' II ∧ (∀ R ∈ T.last, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback X II) R ∧ _root_.Desingularization.LogRegularModels.IsMonomialIdeal T.lastDivisor (_root_.Desingularization.LogRegularModels.pullback X II) R)

def TowerZigzag : Prop := PermissibleBlowup k → ∀ (K : Type u) [Field K] [Algebra k K] (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (X : _root_.Desingularization.LogRegularModels.Model k K)
  (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (T : BlowupTower X π), _root_.Desingularization.LogRegularModels.IsNormalVariety Y → _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I → IsModel Y I X → SncSpace X π →
  (∀ i : Fin T.length, Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem (T.spaces i.castSucc) (_root_.Desingularization.LogRegularModels.pullback Y I) (T.centers i)) → Zigzag Y I X T.last

def MonomialHullEq : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K)
  (P : LogMonomialPresentation π II R), SncSpace X π → R ∈ X → monomialHull π II R = _root_.Desingularization.LogRegularModels.spanIn R (monomial P.coordinates '' (P.initialSize ∪ ⋃ j, P.size j))

def TowerZigzagWithDivisor : Prop := PermissibleBlowup k → ∀ (K : Type u) [Field K] [Algebra k K] (Y : _root_.Desingularization.LogRegularModels.Model k K) (I D₂ : _root_.Desingularization.LogRegularModels.IdealSheaf k K)
  (X : _root_.Desingularization.LogRegularModels.Model k K) (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (T : BlowupTower X π), _root_.Desingularization.LogRegularModels.IsNormalVariety Y → _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I → _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y D₂ → IsModel Y I X → SncSpace X π →
  (∀ R ∈ X, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback Y D₂) R) → Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem X π (_root_.Desingularization.LogRegularModels.pullback Y D₂) →
  (∀ i : Fin T.length, Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem (T.spaces i.castSucc) (_root_.Desingularization.LogRegularModels.pullback Y I) (T.centers i)) → ZigzagWithBoundary Y I D₂ X T.last

def MonomializationTowerOfLinks' : Prop := MonomialHullEq k → PermissibleBlowup k → LogMonomialPersists k → CoordinateChart' k → MonomialSum k → LogPrincipalMonomial k → LogMonomialRound' k →
  OrderBound k → TowerConcatenation k → MonomializationTower' k

end Desingularization.WeakFactorization.MonomialTowers
