import Desingularization.WeakFactorization.Wall.GradedExtensionsAndWalls
import Desingularization.WeakFactorization.MonomialTowers.BlowupTowers
import Desingularization.WeakFactorization.ToroidalFans.SimplicialComplexes
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def IsVariableCoordinate (X : ToricChart k K) (j : Fin X.dim) : Prop := X.numBoundaryCoords ≤ j.val ∧ j.val < X.numPolynomialCoords

def variableExponent (X : ToricChart k K) (j : Fin X.dim) : Fin X.dim → ℤ := Pi.single j 1

def chartWeightIdeal (X : ToricChart k K) (l : ℤ) : _root_.Desingularization.LogRegularModels.IdealSheaf k K := fun R => _root_.Desingularization.LogRegularModels.spanIn R (X.monomial '' {m | m ∈ X.exponentCone ∧ X.weight m = l})

def productsOfLength (A : Set K) (n : ℕ) : Set K := {f | ∃ l : Fin n → K, (∀ t, l t ∈ A) ∧ f = ∏ t, l t}

def weightedSections (A : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (N : ℕ) (sg w : ℤ) (R : Subalgebra k K) : Set K :=
  {g | (0 ≤ sg * w → g ^ N ∈ _root_.Desingularization.LogRegularModels.spanIn R (productsOfLength (A R) (sg * w).toNat)) ∧
       (sg * w < 0 → ∀ h ∈ productsOfLength (A R) (-(sg * w)).toNat, g ^ N * h ∈ R)}

def gradedIdealSum (aa : ℤ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (N : ℕ) (sg : ℤ) (S : Finset ℤ) (w : ℤ) : _root_.Desingularization.LogRegularModels.IdealSheaf k K := fun R =>
  {f | f ∈ R ∧ ∀ g ∈ weightedSections (aa (sg * N)) N sg w R, f * g ∈
    _root_.Desingularization.LogRegularModels.spanIn R {h | ∃ l ∈ S, ∃ a ∈ aa l R, ∃ g' ∈ weightedSections (aa (sg * N)) N sg (w - l) R, h = a * g'}}

structure ToricBasis (X : ToricChart k K) where
  numCoords : ℕ
  numExtra : ℕ
  UnitIndex : Finset (Fin X.dim)
  finite_index : ∀ j ∈ UnitIndex, IsVariableCoordinate X j
  exponentVectors : Fin numCoords ⊕ UnitIndex ⊕ Fin numExtra → (Fin X.dim → ℤ)
  coefficients : Fin numCoords ⊕ UnitIndex ⊕ Fin numExtra → (Fin X.dim → ℤ) →ₗ[ℤ] ℤ
  mem_maximal : ∀ t, X.weight (exponentVectors t) = 0
  dual : ∀ t t', coefficients t (exponentVectors t') = if t = t' then 1 else 0
  span : ∀ m, X.weight m = 0 → m = ∑ t, coefficients t m • exponentVectors t

namespace ToricBasis
variable {X : ToricChart k K} (T : ToricBasis X)
def coordinate (i : Fin T.numCoords) : K := X.monomial (T.exponentVectors (.inl i))
def unit (j : T.UnitIndex) : K := X.monomial (T.exponentVectors (.inr (.inl j)))
def coordShifted (i : Fin T.numCoords) := T.coefficients (.inl i)
def unitShifted (j : T.UnitIndex) := T.coefficients (.inr (.inl j))
def exponentSet : Set (Fin X.dim → ℤ) := {m | X.weight m = 0 ∧ (∀ i, 0 ≤ T.coordShifted i m) ∧ ∀ j, 0 ≤ T.unitShifted j m}
def Marked (m : Fin X.dim → ℤ) : Prop := ∀ j ∈ T.UnitIndex, m j = 0
end ToricBasis

structure ToricChartData (X : ToricChart k K) (N : ℕ) (sg : ℤ) (R : Subalgebra k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) extends ToricBasis X where
  weightMap : Fin X.dim → ℤ
  weightMap_spec : X.weight weightMap = N
  base_condition : ∀ m ∈ X.exponentCone, X.weight m = 0 → m ∈ toToricBasis.exponentSet
  localized : R ∈ _root_.Desingularization.LogRegularModels.spec (X.adjoinMonomials toToricBasis.exponentSet)
  coordinate_nonunit : ∀ i, toToricBasis.coordinate i ∈ _root_.Desingularization.LogRegularModels.nonUnits R
  unit_nonzero : ∀ j, toToricBasis.unit j ∈ _root_.Desingularization.LogRegularModels.nonUnits R
  boundary : _root_.Desingularization.LogRegularModels.radical R (D R) = _root_.Desingularization.LogRegularModels.radical R {∏ i, toToricBasis.coordinate i}
  unit_exponent : ∀ j : toToricBasis.UnitIndex, ∀ m, X.weight m = 0 → toToricBasis.unitShifted j m = m j
  weightMap_finite : ∀ j ∈ toToricBasis.UnitIndex, weightMap j = 0
  unit_eq : chartWeightIdeal X (sg * N) R = _root_.Desingularization.LogRegularModels.spanIn R {X.monomial (sg • weightMap)}
  second_condition : ∀ i, ∀ j, IsVariableCoordinate X j → ∀ m ∈ X.exponentCone, X.weight m = X.weight (variableExponent X j) → 0 ≤ toToricBasis.coordShifted i (m - variableExponent X j)
  third_condition : ∀ e ∈ X.exponentCone, (∀ i, 0 ≤ toToricBasis.coordShifted i ((N : ℤ) • e - X.weight e • weightMap)) ∧
    ∀ j, 0 ≤ toToricBasis.unitShifted j ((N : ℤ) • e - X.weight e • weightMap)
  third_condition_strong : ∃ e ∈ X.exponentCone, 0 < sg * X.weight e ∧ (∀ i, toToricBasis.coordShifted i ((N : ℤ) • e - X.weight e • weightMap) = 0) ∧
    ∀ j, toToricBasis.unitShifted j ((N : ℤ) • e - X.weight e • weightMap) = 0

def ToricChartData.coordinateExponent {X : ToricChart k K} {N : ℕ} {sg : ℤ} {R : Subalgebra k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : ToricChartData X N sg R D)
    (i : Fin T.numCoords) (m : Fin X.dim → ℤ) : ℚ := (T.coordShifted i ((N : ℤ) • m - X.weight m • T.weightMap) : ℚ) / N

def GoodChart (X : ToricChart k K) : Prop :=
  (∃ χ, X.weight χ = 1) ∧ (∀ f : K, ∃ a ∈ X.center, ∃ b ∈ X.center, b ≠ 0 ∧ f = a / b) ∧
  ∀ (N : ℕ) (sg : ℤ) (R : Subalgebra k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (T : ToricChartData X N sg R D),
    IsRegularLocalRing R ∧
    (∃ (d : ℕ) (zz : Fin d → K), (∀ l, zz l ∈ R) ∧
      _root_.Desingularization.LogRegularModels.nonUnits R = _root_.Desingularization.LogRegularModels.spanIn R (Set.range T.coordinate ∪ Set.range T.unit ∪ Set.range zz) ∧
      ringKrullDim R = (T.numCoords + T.UnitIndex.card + d : ℕ)) ∧
    (∀ m, X.weight m = 0 → _root_.Desingularization.LogRegularModels.IsUnitIn R (X.monomial m / ((∏ i, T.coordinate i ^ T.coordShifted i m) * ∏ j, T.unit j ^ T.unitShifted j m))) ∧
    ∀ m, X.weight m = 0 → (X.monomial m ∈ R ↔ m ∈ T.exponentSet)

structure CoefficientFamily {X : ToricChart k K} {N : ℕ} {sg : ℤ} {R : Subalgebra k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : ToricChartData X N sg R D) where
  coefficient : ℤ → Fin X.dim → ℤ
  weight : ∀ l, X.weight (coefficient l) = l
  marked : ∀ l, T.Marked (coefficient l)
  order : ∀ l i, 0 ≤ T.coordinateExponent i (coefficient l)
  periodic : ∀ l i, T.coordinateExponent i (coefficient (l + N) - coefficient l - T.weightMap) = 0

def coefficientIdeal (X : ToricChart k K) (c : ℤ → Fin X.dim → ℤ) (S : Finset ℤ) (w : ℤ) : _root_.Desingularization.LogRegularModels.IdealSheaf k K := fun R =>
  _root_.Desingularization.LogRegularModels.spanIn R (X.monomial '' {f | ∃ m ∈ X.exponentCone, X.weight m ∈ S ∧ f = m + c (w - X.weight m) - c w})

def LevelCondition {X : ToricChart k K} {N : ℕ} {sg : ℤ} {R : Subalgebra k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : ToricChartData X N sg R D)
    (Λ : Finset ℤ) (r : ℕ) : Prop :=
  ∀ S ⊆ Λ, Λ.card < S.card + r → ∃ g ∈ X.exponentCone, T.Marked g ∧ X.weight g ∈ S ∧
    ∀ m ∈ X.exponentCone, X.weight m ∈ S → ∀ i, T.coordinateExponent i g ≤ T.coordinateExponent i m

def IsLogMonomialWrtBasis {X : ToricChart k K} (T : ToricBasis X) (II : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) : Prop :=
  ∃ nn : Option T.UnitIndex → Finset (Fin T.numCoords → ℕ),
    II R = _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ o, ∃ e ∈ nn o, f = (∏ i, T.coordinate i ^ e i) * Option.elim o 1 T.unit}

def KeyCondition {X : ToricChart k K} (T : ToricBasis X) (Tc : Finset (Fin T.numCoords ⊕ T.UnitIndex ⊕ Fin T.numExtra)) : Prop :=
  ∀ j : T.UnitIndex, (.inr (.inl j)) ∈ Tc → ∀ m ∈ X.exponentCone, X.weight m = X.weight (variableExponent X j) →
    0 ≤ ∑ t ∈ Tc, T.coefficients t (m - variableExponent X j)

def CoordinatesWithCenter {X : ToricChart k K} (T : ToricBasis X) (Tc : Finset (Fin T.numCoords ⊕ T.UnitIndex ⊕ Fin T.numExtra)) (C : _root_.Desingularization.LogRegularModels.IdealSheaf k K)
    (R : Subalgebra k K) : Prop :=
  Tc.Nonempty ∧ (∀ l ∈ Tc, ∀ l', l ≠ .inr (.inr l')) ∧ C R = _root_.Desingularization.LogRegularModels.spanIn R (X.monomial '' (T.exponentVectors '' (Tc : Set _)))

end

structure WallSideData (k K L : Type u) [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L] where
  fieldMap : GradedExtension k K L
  baseSpace : _root_.Desingularization.LogRegularModels.Model k K
  centerIdeal : _root_.Desingularization.LogRegularModels.IdealSheaf k K
  wallSpace : Wall fieldMap baseSpace centerIdeal
  sign : ℤ
  bound' : ℕ
  chamberIndex : Subalgebra k K → ToricChart k K
  restrictedSpace : _root_.Desingularization.LogRegularModels.Model k K
  restrictedDivisor : _root_.Desingularization.LogRegularModels.IdealSheaf k K
  divisorAbove : _root_.Desingularization.LogRegularModels.IdealSheaf k K

namespace WallSideData
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L] (S : WallSideData k K L)
def chamber : Chamber S.fieldMap := if S.sign = 1 then S.wallSpace.plus else S.wallSpace.minus
def bound : ℕ := S.wallSpace.weightBound
noncomputable def weights : Finset ℤ := weightRange S.bound'
noncomputable def weightedSpace : _root_.Desingularization.LogRegularModels.Model k K := weightedModel S.fieldMap S.wallSpace S.bound'
def _root_.Desingularization.WeakFactorization.ToricTowers.WallSideData.weightIdeal (l : ℤ) : _root_.Desingularization.LogRegularModels.IdealSheaf k K := _root_.Desingularization.LogRegularModels.pullback S.wallSpace.space (_root_.Desingularization.WeakFactorization.weightIdeal S.fieldMap S.wallSpace.charts l)
def Admissible : Prop := (S.sign = 1 ∨ S.sign = -1) ∧ 0 < S.bound' ∧
  (∀ l ∈ S.weights, ∀ x ∈ S.wallSpace.space, ∃ f ∈ _root_.Desingularization.WeakFactorization.weightIdeal S.fieldMap S.wallSpace.charts l x, f ≠ 0) ∧
  (∀ x ∈ S.wallSpace.space, (S.chamberIndex x).IsChartAt S.fieldMap S.wallSpace x ∧ (S.chamberIndex x).IsNormalized S.bound' ∧
    ∀ j, IsVariableCoordinate (S.chamberIndex x) j → (S.chamberIndex x).weight (variableExponent (S.chamberIndex x) j) ∈ S.weights) ∧
  (∀ R ∈ S.chamber.space, ∃ x ∈ S.wallSpace.space, _root_.Desingularization.LogRegularModels.Dominates R x) ∧
  IsChamberResolution S.fieldMap S.chamber S.restrictedSpace S.restrictedDivisor ∧ IsWeightedModelData S.fieldMap S.wallSpace S.bound' S.divisorAbove
def ToricEverywhere (X : _root_.Desingularization.LogRegularModels.Model k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) : Prop :=
  ∀ x ∈ S.wallSpace.space, ∀ R ∈ X, _root_.Desingularization.LogRegularModels.Dominates R x → Nonempty (ToricChartData (S.chamberIndex x) S.bound S.sign R D)
def AllLevelsGood (X : _root_.Desingularization.LogRegularModels.Model k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (r : ℕ) : Prop :=
  ∀ x ∈ S.wallSpace.space, ∀ R ∈ X, _root_.Desingularization.LogRegularModels.Dominates R x → ∃ T : ToricChartData (S.chamberIndex x) S.bound S.sign R D, LevelCondition T S.weights r
def LiesOver (X : _root_.Desingularization.LogRegularModels.Model k K) : Prop := ∀ R ∈ X, ∃ x ∈ S.wallSpace.space, _root_.Desingularization.LogRegularModels.Dominates R x
def WeightedDominates : Prop := ∀ (X : _root_.Desingularization.LogRegularModels.Model k K) (R R0 : Subalgebra k K), _root_.Desingularization.LogRegularModels.IsNormalVariety X → R ∈ X → R0 ∈ S.wallSpace.space →
  _root_.Desingularization.LogRegularModels.Dominates R R0 → Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback S.wallSpace.space (idealProduct (_root_.Desingularization.WeakFactorization.weightIdeal S.fieldMap S.wallSpace.charts) (weightRange S.bound'))) R → ∃ Rt ∈ S.weightedSpace, _root_.Desingularization.LogRegularModels.Dominates R Rt
def ToricAlongTower {X0 : _root_.Desingularization.LogRegularModels.Model k K} {D0 : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : MonomialTowers.BlowupTower X0 D0) : Prop := ∀ q, S.ToricEverywhere (T.spaces q) (T.divisors q)
end WallSideData

section
variable (k : Type u) [Field k] [PerfectField k]

def ChartGeneration : Prop := ∀ (K L : Type u) [Field K] [Algebra k K] [Field L] [Algebra k L]
  (F : GradedExtension k K L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (Wd : Wall F Y I) (x : Subalgebra k K) (X : ToricChart k K),
  x ∈ Wd.space → X.IsChartAt F Wd x → ∀ m, X.weight m = 0 → m ∈ AddSubgroup.closure X.zeroWeightCone

def WeightIdealLocal' : Prop := ∀ (K L : Type u) [Field K] [Algebra k K] [Field L] [Algebra k L] (S : WallSideData k K L),
  S.Admissible → ∀ x ∈ S.wallSpace.space, ∀ R : Subalgebra k K, Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R → _root_.Desingularization.LogRegularModels.Dominates R x → ∀ l, S.weightIdeal l R = chartWeightIdeal (S.chamberIndex x) l R

def GoodChartOfIsChartAt : Prop := ∀ (K L : Type u) [Field K] [Algebra k K] [Field L] [Algebra k L]
  (F : GradedExtension k K L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (Wd : Wall F Y I) (x : Subalgebra k K) (X : ToricChart k K),
  x ∈ Wd.space → X.IsChartAt F Wd x → GoodChart X

def WeightedMonomial : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : ToricChart k K) (N : ℕ) (sg : ℤ)
  (R : Subalgebra k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (T : ToricChartData X N sg R D), GoodChart X → 0 < N → (sg = 1 ∨ sg = -1) →
  ∀ w : ℤ, ∃ c, X.weight c = w ∧ T.Marked c ∧ weightedSections (chartWeightIdeal X (sg * N)) N sg w R = _root_.Desingularization.LogRegularModels.spanIn R {X.monomial c}

def InitialToric : Prop := ∀ (K L : Type u) [Field K] [Algebra k K] [Field L] [Algebra k L] (S : WallSideData k K L),
  S.Admissible → S.LiesOver S.restrictedSpace ∧ S.ToricEverywhere S.restrictedSpace S.restrictedDivisor

def InvariantStep' : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : ToricChart k K) (N : ℕ) (sg : ℤ)
  (R : Subalgebra k K) (D C : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (T : ToricChartData X N sg R D) (Tc : Finset (Fin T.numCoords ⊕ T.UnitIndex ⊕ Fin T.numExtra)),
  GoodChart X → D R ⊆ R → CoordinatesWithCenter T.toToricBasis Tc C R → KeyCondition T.toToricBasis Tc →
  ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup {R} C, ∃ T' : ToricChartData X N sg R' (_root_.Desingularization.LogRegularModels.pullback {R} (Desingularization.SemistableReduction.BallPresentations.mulIdeal D C)), T'.UnitIndex ⊆ T.UnitIndex

def LevelPersists : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : ToricChart k K) (N : ℕ) (sg : ℤ)
  (R R' : Subalgebra k K) (D D' : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (T : ToricChartData X N sg R D) (T' : ToricChartData X N sg R' D') (Λ : Finset ℤ) (r : ℕ),
  GoodChart X → _root_.Desingularization.LogRegularModels.Dominates R' R → T'.UnitIndex ⊆ T.UnitIndex → LevelCondition T Λ r → LevelCondition T' Λ r

def LogMonomialOfLevel' : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : ToricChart k K) (N : ℕ) (sg : ℤ)
  (R : Subalgebra k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (T : ToricChartData X N sg R D) (Λ : Finset ℤ) (r : ℕ), GoodChart X → 0 < N →
  (sg = 1 ∨ sg = -1) → (∀ j, IsVariableCoordinate X j → X.weight (variableExponent X j) ∈ Λ) → LevelCondition T Λ r →
  ∀ (cf : CoefficientFamily T), (∀ l i, T.coordinateExponent i (cf.coefficient l) < 1) → ∀ S ⊆ Λ, S.card + r = Λ.card → ∀ w : ℤ, IsLogMonomialWrtBasis T.toToricBasis (coefficientIdeal X cf.coefficient S w) R

def CoefficientIdealOfToric : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : ToricChart k K) (N : ℕ) (sg : ℤ)
  (R : Subalgebra k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (T : ToricChartData X N sg R D), GoodChart X → 0 < N → (sg = 1 ∨ sg = -1) →
  ∃ cf : CoefficientFamily T, (∀ l i, T.coordinateExponent i (cf.coefficient l) < 1) ∧ ∀ S w, gradedIdealSum (chartWeightIdeal X) N sg S w R = coefficientIdeal X cf.coefficient S w R

def LogMonomialPresentationOfBasis' : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : ToricChart k K) (N : ℕ) (sg : ℤ)
  (R : Subalgebra k K) (D II : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (T : ToricChartData X N sg R D), GoodChart X → Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R → IsLogMonomialWrtBasis T.toToricBasis II R →
  (∃ e ∈ II R, e ≠ 0) →
  ∃ Pp : MonomialTowers.LogMonomialPresentation D II R, ∃ (ex : Fin Pp.coordinates.r ≃ Fin T.numCoords) (ey : Fin Pp.coefficient' ≃ T.UnitIndex),
    (∀ i, ((Pp.coordinates.e i : Kˣ) : K) = T.coordinate (ex i)) ∧ (∀ j, Pp.coordinates.y (Pp.unit j) = T.unit (ey j))

def KeyConditionOfPresentation : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : ToricChart k K) (N : ℕ) (sg : ℤ)
  (R : Subalgebra k K) (D C : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (T : ToricChartData X N sg R D) (cf : CoefficientFamily T) (Λ S : Finset ℤ) (w : ℤ)
  (h : Fin X.dim → ℤ) (II' : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (A : Finset T.UnitIndex) (io : Option (Fin T.numCoords)), GoodChart X → 0 < N →
  (sg = 1 ∨ sg = -1) → S ⊆ Λ → (∀ j, IsVariableCoordinate X j → X.weight (variableExponent X j) ∈ Λ) → T.Marked h →
  coefficientIdeal X cf.coefficient S w R = _root_.Desingularization.LogRegularModels.spanIn R ((X.monomial h * ·) '' II' R) → IsLogMonomialWrtBasis T.toToricBasis II' R →
  (∀ j ∈ A, T.unit j ∈ II' R) → II' R ⊆ C R →
  C R = _root_.Desingularization.LogRegularModels.spanIn R (T.unit '' (A : Set _) ∪ Option.elim io ∅ (fun i => {T.coordinate i})) →
  KeyCondition T.toToricBasis ((A.map ⟨fun j => .inr (.inl j), fun _ _ h => by simpa using h⟩) ∪
    Option.elim io ∅ (fun i => {.inl i}))

def LastLevel' : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : ToricChart k K) (N : ℕ) (sg : ℤ)
  (R : Subalgebra k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (T : ToricChartData X N sg R D) (cf : CoefficientFamily T) (Λ : Finset ℤ) (r : ℕ), GoodChart X →
  0 < N → (sg = 1 ∨ sg = -1) → (∀ j, IsVariableCoordinate X j → X.weight (variableExponent X j) ∈ Λ) → r < Λ.card → (∀ l ∈ Λ, ∃ m ∈ X.exponentCone, X.weight m = l) → LevelCondition T Λ r →
  (∀ S ⊆ Λ, S.card + r = Λ.card →
    (∀ w : ℤ, 0 ≤ w → w < N → Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (coefficientIdeal X cf.coefficient S w) R ∧ _root_.Desingularization.LogRegularModels.IsMonomialIdeal D (coefficientIdeal X cf.coefficient S w) R) ∧
    Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (fun R₀ => _root_.Desingularization.LogRegularModels.spanIn R₀ (⋃ w ∈ Finset.range N,
      {f | ∃ g ∈ coefficientIdeal X cf.coefficient S w R₀, f = g ^ N * X.monomial ((N : ℤ) • cf.coefficient w - (w : ℤ) • T.weightMap)})) R) →
  LevelCondition T Λ (r + 1)

def LevelStep' : Prop := ∀ (K L : Type u) [Field K] [Algebra k K] [Field L] [Algebra k L] (S : WallSideData k K L)
  (T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor) (r : ℕ),
  S.Admissible → _root_.Desingularization.LogRegularModels.IsCoherentIdeal S.baseSpace S.centerIdeal → _root_.Desingularization.LogRegularModels.IsNormalVariety S.baseSpace → r < S.weights.card → (∀ q, IsRegularSpace (T.spaces q) ∧ _root_.Desingularization.LogRegularModels.IsNormalVariety (T.spaces q)) →
  (∀ q : Fin T.length, Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem (T.spaces q.castSucc) (_root_.Desingularization.LogRegularModels.pullback S.baseSpace S.centerIdeal) (T.centers q)) → S.LiesOver T.last →
  S.ToricEverywhere T.last T.lastDivisor → S.AllLevelsGood T.last T.lastDivisor r →
  ∃ T' : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor, T.length ≤ T'.length ∧ (∀ (q : Fin T'.length) (hq : q.val < T.length), T'.centers q = T.centers ⟨q, hq⟩) ∧
    (∀ q, IsRegularSpace (T'.spaces q) ∧ _root_.Desingularization.LogRegularModels.IsNormalVariety (T'.spaces q)) ∧
    (∀ q : Fin T'.length, Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem (T'.spaces q.castSucc) (_root_.Desingularization.LogRegularModels.pullback S.baseSpace S.centerIdeal) (T'.centers q)) ∧ S.LiesOver T'.last ∧
    S.ToricEverywhere T'.last T'.lastDivisor ∧ S.AllLevelsGood T'.last T'.lastDivisor (r + 1) ∧ (S.ToricAlongTower T → S.ToricAlongTower T')

def CanonicalToroidal : Prop := ∀ (K L : Type u) [Field K] [Algebra k K] [Field L] [Algebra k L] (S : WallSideData k K L)
  (X : _root_.Desingularization.LogRegularModels.Model k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K), S.Admissible → S.WeightedDominates → _root_.Desingularization.LogRegularModels.IsNormalVariety X → (∀ R ∈ X, ∃ R' ∈ S.chamber.space, _root_.Desingularization.LogRegularModels.Dominates R R') →
  S.LiesOver X → S.ToricEverywhere X D → S.AllLevelsGood X D S.weights.card →
  ∀ R ∈ X, (∃ Rt ∈ S.weightedSpace, _root_.Desingularization.LogRegularModels.Dominates R Rt) ∧ (∀ Rt ∈ S.weightedSpace, _root_.Desingularization.LogRegularModels.Dominates R Rt → Desingularization.WeakFactorization.ToroidalFans.ToricChartOver k S.divisorAbove Rt R) ∧
    _root_.Desingularization.LogRegularModels.radical R (D R) = _root_.Desingularization.LogRegularModels.radical R (_root_.Desingularization.LogRegularModels.pullback S.weightedSpace S.divisorAbove R)

def CentersOff : Prop := ∀ (K L : Type u) [Field K] [Algebra k K] [Field L] [Algebra k L] (S : WallSideData k K L)
  (T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor) (DZ : _root_.Desingularization.LogRegularModels.IdealSheaf k K), S.Admissible → _root_.Desingularization.LogRegularModels.IsCoherentIdeal S.wallSpace.space DZ →
  (∀ q, IsRegularSpace (T.spaces q) ∧ _root_.Desingularization.LogRegularModels.IsNormalVariety (T.spaces q)) → S.LiesOver T.last →
  (∀ R ∈ T.last, (∃ Rt ∈ S.weightedSpace, _root_.Desingularization.LogRegularModels.Dominates R Rt) ∧ _root_.Desingularization.LogRegularModels.radical R (T.lastDivisor R) = _root_.Desingularization.LogRegularModels.radical R (_root_.Desingularization.LogRegularModels.pullback S.weightedSpace S.divisorAbove R)) →
  (∀ Rt ∈ S.weightedSpace, (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback S.wallSpace.space DZ Rt → (1 : K) ∈ S.divisorAbove Rt) →
  ∀ (q : Fin T.length), ∀ R ∈ T.spaces q.castSucc, (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback S.wallSpace.space DZ R → (1 : K) ∈ T.centers q R

def SncOfToric : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : ToricChart k K) (N : ℕ) (sg : ℤ)
  (R : Subalgebra k K) (D π : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (T : ToricChartData X N sg R D), GoodChart X → Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R →
  _root_.Desingularization.LogRegularModels.radical R (π R) = _root_.Desingularization.LogRegularModels.radical R (D R) → _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings π R

def LogMonomialLift : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : ToricChart k K) (N : ℕ) (sg : ℤ)
  (R R' : Subalgebra k K) (D D' II II' : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (T : ToricChartData X N sg R D) (T' : ToricChartData X N sg R' D'),
  GoodChart X → _root_.Desingularization.LogRegularModels.Dominates R' R → T'.UnitIndex ⊆ T.UnitIndex → IsLogMonomialWrtBasis T.toToricBasis II R → II' R' = _root_.Desingularization.LogRegularModels.spanIn R' (II R) →
  IsLogMonomialWrtBasis T'.toToricBasis II' R'

def CoefficientFamilyLift : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : ToricChart k K) (N : ℕ) (sg : ℤ)
  (R R' : Subalgebra k K) (D D' : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (T : ToricChartData X N sg R D) (T' : ToricChartData X N sg R' D'),
  GoodChart X → 0 < N → _root_.Desingularization.LogRegularModels.Dominates R' R → T'.UnitIndex ⊆ T.UnitIndex → ∀ cf : CoefficientFamily T, ∃ cf' : CoefficientFamily T', cf'.coefficient = cf.coefficient

def KeyConditionOfPresentationCenter : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : ToricChart k K) (N : ℕ) (sg : ℤ)
  (R : Subalgebra k K) (D C : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (T : ToricChartData X N sg R D) (cf : CoefficientFamily T) (Λ S : Finset ℤ) (w : ℤ)
  (A : Finset T.UnitIndex) (io : Option (Fin T.numCoords)) (G : Set (Fin T.numCoords → ℕ)), GoodChart X → 0 < N → (sg = 1 ∨ sg = -1) →
  S ⊆ Λ → (∀ j, IsVariableCoordinate X j → X.weight (variableExponent X j) ∈ Λ) → G.Nonempty →
  (∀ j ∈ A, ∀ a ∈ G, (∏ i, T.coordinate i ^ a i) * T.unit j ∈ coefficientIdeal X cf.coefficient S w R) →
  coefficientIdeal X cf.coefficient S w R ⊆ _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ g ∈ C R, ∃ a ∈ G, f = g * ∏ i, T.coordinate i ^ a i} →
  C R = _root_.Desingularization.LogRegularModels.spanIn R (T.unit '' (A : Set _) ∪ Option.elim io ∅ (fun i => {T.coordinate i})) →
  KeyCondition T.toToricBasis ((A.map ⟨fun j => .inr (.inl j), fun _ _ h => by simpa using h⟩) ∪
    Option.elim io ∅ (fun i => {.inl i}))

def ToricOutcome : Prop := ∀ (K L : Type u) [Field K] [Algebra k K] [Field L] [Algebra k L] (S : WallSideData k K L),
  S.Admissible → S.WeightedDominates → _root_.Desingularization.LogRegularModels.IsCoherentIdeal S.baseSpace S.centerIdeal → _root_.Desingularization.LogRegularModels.IsNormalVariety S.baseSpace → IsModel S.baseSpace S.centerIdeal S.restrictedSpace → IsRegularSpace S.restrictedSpace →
  ∃ T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor, (∀ q, IsRegularSpace (T.spaces q) ∧ _root_.Desingularization.LogRegularModels.IsNormalVariety (T.spaces q)) ∧
    (∀ q : Fin T.length, Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem (T.spaces q.castSucc) (_root_.Desingularization.LogRegularModels.pullback S.baseSpace S.centerIdeal) (T.centers q)) ∧
    Zigzag S.baseSpace S.centerIdeal S.restrictedSpace T.last ∧ S.ToricAlongTower T ∧ S.AllLevelsGood T.last T.lastDivisor S.weights.card ∧
    ∀ R ∈ T.last, (∃ Rt ∈ S.weightedSpace, _root_.Desingularization.LogRegularModels.Dominates R Rt) ∧
      (∀ Rt ∈ S.weightedSpace, _root_.Desingularization.LogRegularModels.Dominates R Rt → Desingularization.WeakFactorization.ToroidalFans.ToricChartOver k S.divisorAbove Rt R) ∧
      _root_.Desingularization.LogRegularModels.radical R (T.lastDivisor R) = _root_.Desingularization.LogRegularModels.radical R (_root_.Desingularization.LogRegularModels.pullback S.weightedSpace S.divisorAbove R)

end

end Desingularization.WeakFactorization.ToricTowers
