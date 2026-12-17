import Desingularization.WeakFactorization.Wall.GradedExtensionsAndWalls
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization
open Desingularization.SemistableReduction.BallPresentations

universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

def chamberModel (F : GradedExtension k K L) (C : Chamber F) (N : ℕ) : _root_.Desingularization.LogRegularModels.Model k K :=
  _root_.Desingularization.LogRegularModels.normalizedBlowup C.space (idealProduct (weightIdeal F C.charts) ((Finset.Ioo (-(N : ℤ)) N).erase 0))

namespace ToricChart
variable (C : ToricChart k K)

def invertedCone (Inv : Finset (Fin C.dim)) : Set (Fin C.dim → ℤ) := {m | ∀ j : Fin C.dim, (j : ℕ) < C.numPolynomialCoords → j ∉ Inv → 0 ≤ m j}

end ToricChart

def ExistsToricPointOnBlowup : Prop := ∀ {k K : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K] (C : ToricChart k K)
  (Inv : Finset (Fin C.dim)) (S : Finset ℤ) (R1 R : Subalgebra k K),
  (∀ j ∈ Inv, (j : ℕ) < C.numPolynomialCoords) →
  (∀ j : Fin C.dim, C.numBoundaryCoords ≤ (j : ℕ) → (j : ℕ) < C.numPolynomialCoords →
    ∃ l ∈ S, ∃ κ, κ ∈ C.invertedCone Inv ∧ -κ ∈ C.invertedCone Inv ∧ C.coordWeight j = l + C.weight κ) →
  C.IsSmoothAt C.center → (∀ l : ℤ, ∃ m ∈ C.invertedCone Inv, C.weight m = l) → ∑ l ∈ S, l = 0 →
  R1 ∈ _root_.Desingularization.LogRegularModels.spec (C.adjoinMonomials {m | m ∈ C.invertedCone Inv ∧ C.weight m = 0}) →
  R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup {R1} (idealProduct (fun l R' => _root_.Desingularization.LogRegularModels.spanIn R' (C.monomial '' {m | m ∈ C.invertedCone Inv ∧ C.weight m = l})) S) →
  ∀ (g : ℤ → (Fin C.dim → ℤ)) (κ : Fin C.dim → (Fin C.dim → ℤ)) (lj : Fin C.dim → ℤ),
    (∀ l ∈ S, g l ∈ C.invertedCone Inv ∧ C.weight (g l) = l ∧
      _root_.Desingularization.LogRegularModels.spanIn R (C.monomial '' {m | m ∈ C.invertedCone Inv ∧ C.weight m = l}) = _root_.Desingularization.LogRegularModels.spanIn R {C.monomial (g l)}) →
    (∀ j : Fin C.dim, C.numBoundaryCoords ≤ (j : ℕ) → (j : ℕ) < C.numPolynomialCoords →
      lj j ∈ S ∧ κ j ∈ C.invertedCone Inv ∧ -κ j ∈ C.invertedCone Inv ∧ C.coordWeight j = lj j + C.weight (κ j)) →
    ∃ T : ToricPoint C R (fun R' => _root_.Desingularization.LogRegularModels.spanIn R' (C.monomial '' C.boundaryWeightProductExponentsOff (C.invertedCone Inv) Inv S)),
      (∀ j, j ∈ T.freeCoords ↔ C.numBoundaryCoords ≤ (j : ℕ) ∧ (j : ℕ) < C.numPolynomialCoords ∧ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R (C.monomial (Pi.single j 1 - κ j - g (lj j)))) ∧
      ∀ j ∈ T.freeCoords, T.freeGenerator j = Pi.single j 1 - κ j - g (lj j)

def ToricPointLiftsToBlowup : Prop := ∀ {k K : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K] (C : ToricChart k K)
  (R : Subalgebra k K) (D J : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (T : ToricPoint C R D) (R' : Subalgebra k K),
  C.IsSmoothAt C.center → D R ⊆ R → (∃ S : Set (Fin C.dim → ℤ), S.Finite ∧ S.Nonempty ∧ S ⊆ T.faceMonoid ∧ J R = _root_.Desingularization.LogRegularModels.spanIn R (C.monomial '' S)) →
  R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup {R} J → ∃ T' : ToricPoint C R' (_root_.Desingularization.LogRegularModels.pullback {R} D), T.freeCoords ⊆ T'.freeCoords ∧ (∀ j ∈ T'.freeCoords, j ∈ T.freeCoords ∧ T'.freeGenerator j = T.freeGenerator j) ∧
    T.faceMonoid ≤ T'.faceMonoid

def ToricPointMonoidSplits : Prop := ∀ {k K : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K] (C : ToricChart k K)
  (R : Subalgebra k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (T : ToricPoint C R D),
  C.IsSmoothAt C.center → _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings D R →
  ∃ (a b : ℕ) (e : AddSubgroup.closure (T.faceMonoid : Set (Fin C.dim → ℤ)) ≃+ (Fin a → ℤ) × (Fin b → ℤ)),
    ∀ q : AddSubgroup.closure (T.faceMonoid : Set (Fin C.dim → ℤ)), (q : Fin C.dim → ℤ) ∈ T.faceMonoid ↔ ∀ i, 0 ≤ (e q).1 i

def GoodOfToricPoint : Prop := ∀ {k K : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K] (C : ToricChart k K)
  (R : Subalgebra k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (T : ToricPoint C R D), C.IsSmoothAt C.center → _root_.Desingularization.LogRegularModels.IsLogRegular D R

def DominatesWeightedModel : Prop := ∀ {k K L : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K] [Field L] [Algebra k L]
  (F : GradedExtension k K L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (Wd : Wall F Y I) (N' : ℕ) (X : _root_.Desingularization.LogRegularModels.Model k K) (R R0 : Subalgebra k K),
  _root_.Desingularization.LogRegularModels.IsNormalVariety X → R ∈ X → R0 ∈ Wd.space → _root_.Desingularization.LogRegularModels.Dominates R R0 →
  Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback Wd.space (idealProduct (weightIdeal F Wd.charts) (weightRange N'))) R →
  ∃ Rt ∈ weightedModel F Wd N', _root_.Desingularization.LogRegularModels.Dominates R Rt

def ChamberResolutionIsModel : Prop := ∀ {k K L : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K] [Field L] [Algebra k L]
  (F : GradedExtension k K L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (Wd : Wall F Y I) (C : Chamber F) (X : _root_.Desingularization.LogRegularModels.Model k K) (Dr : _root_.Desingularization.LogRegularModels.IdealSheaf k K),
  _root_.Desingularization.LogRegularModels.IsNormalVariety Y → _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I → (Wd.minus = C ∨ Wd.plus = C) → IsChamberResolution F C X Dr → IsModel Y I X

def chamberBoundaryIdeal (F : GradedExtension k K L) (C : Chamber F) : _root_.Desingularization.LogRegularModels.IdealSheaf k K :=
  fun R1 => {g | g ∈ R1 ∧ ∀ A ∈ C.charts, R1 ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero A) → ∀ R' ∈ _root_.Desingularization.LogRegularModels.spec A, R1 ≤ F.degreeZero R' → F.embedding g ∈ _root_.Desingularization.LogRegularModels.radical R' (C.boundary R')}

def ChamberChartExists : Prop := ∀ {k K L : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K] [Field L]
  [Algebra k L] (F : GradedExtension k K L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (Wd : Wall F Y I) (C : Chamber F),
  (Wd.minus = C ∨ Wd.plus = C) → ∀ R1 ∈ C.space, ∀ R0 ∈ Wd.space, _root_.Desingularization.LogRegularModels.Dominates R1 R0 → ∀ Ch : ToricChart k K,
    Ch.IsChartAt F Wd R0 → ∃ Inv : Finset (Fin Ch.dim), (∀ j ∈ Inv, (j : ℕ) < Ch.numPolynomialCoords) ∧
      R1 ∈ _root_.Desingularization.LogRegularModels.spec (Ch.adjoinMonomials {m | m ∈ Ch.invertedCone Inv ∧ Ch.weight m = 0}) ∧
      (∀ l : ℤ, weightIdeal F C.charts l R1 = _root_.Desingularization.LogRegularModels.spanIn R1 (Ch.monomial '' {m | m ∈ Ch.invertedCone Inv ∧ Ch.weight m = l})) ∧
      _root_.Desingularization.LogRegularModels.radical R1 (chamberBoundaryIdeal F C R1) = _root_.Desingularization.LogRegularModels.radical R1 (_root_.Desingularization.LogRegularModels.spanIn R1 (Ch.monomial '' Ch.boundaryExponentsOff (Ch.invertedCone Inv) Inv)) ∧
      (∀ s : ℤ, (s = 1 ∧ Wd.plus = C ∨ s = -1 ∧ Wd.minus = C) →
        (∃ κ, κ ∈ Ch.exponentCone ∧ -κ ∈ Ch.invertedCone Inv ∧ Ch.weight κ = s * Wd.weightBound) ∧
        ∃ j0 : Fin Ch.dim, ((j0 : ℕ) < Ch.numPolynomialCoords ∧ j0 ∈ Inv ∧ 0 < s * Ch.coordWeight j0) ∨ Ch.numPolynomialCoords ≤ (j0 : ℕ)) ∧
      ((1 : K) ∈ chamberBoundaryIdeal F C R1 → ∃ κ1, κ1 ∈ Ch.invertedCone Inv ∧ -κ1 ∈ Ch.invertedCone Inv ∧ Ch.weight κ1 = 1) ∧
      ((∀ A ∈ C.charts, R1 ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero A) → ∃ t ∈ A, t ≠ 0 ∧ t⁻¹ ∈ A ∧ t ∈ F.homogeneousPart 1) → _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (chamberBoundaryIdeal F C) R1)

def ChamberModelFromCharts : Prop := NormalizedChartsExist.{u} → ExistsToricPointOnBlowup.{u} → ToricPointLiftsToBlowup.{u} → ToricPointMonoidSplits.{u} → GoodOfToricPoint.{u} →
  ChamberChartExists.{u} → ChamberResolutionExists'.{u}

def ChamberDivisorTrivialAwayFromWall : Prop := ∀ {k K L : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K] [Field L]
  [Algebra k L] (F : GradedExtension k K L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (Wd : Wall F Y I) (C : Chamber F) (N' : ℕ),
  0 < N' → (Wd.minus = C ∨ Wd.plus = C) → ∀ R1 ∈ C.space, (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback Wd.space (weightedWallDivisorIdeal F Wd.charts Wd.boundary N') R1 →
    ∀ A ∈ C.charts, R1 ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero A) → ∀ R' ∈ _root_.Desingularization.LogRegularModels.spec A, R1 ≤ F.degreeZero R' → (1 : L) ∈ C.boundary R'

end Desingularization.WeakFactorization
