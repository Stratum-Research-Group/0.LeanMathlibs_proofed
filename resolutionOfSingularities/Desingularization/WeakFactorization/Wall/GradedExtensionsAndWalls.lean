import Desingularization.WeakFactorization.ChamberChain.ChamberChains
import Desingularization.SemistableReduction.SeriesFamilies.MuGradingWall
import Desingularization.SemistableReduction.SeriesFamilies.TorificChartMonoid
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization
open Desingularization.SemistableReduction.BallPresentations

universe u

structure GradedExtension (k K L : Type u) [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L] where
  embedding : K →ₐ[k] L
  gradingElement : L
  transcendental : Transcendental embedding.fieldRange gradingElement
  adjoin_eq_top : IntermediateField.adjoin k (Set.range embedding ∪ {gradingElement}) = ⊤
  grading : _root_.Desingularization.LogRegularModels.TorusGrading k L 1
  mem_grading_iff : ∀ (n : ℤ) (x : L), x ∈ grading.pc (fun _ => n) ↔ Desingularization.SemistableReduction.BallFamilies.HasMuWeight embedding gradingElement n x

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

namespace GradedExtension

def homogeneousPart (F : GradedExtension k K L) (n : ℤ) : Submodule k L := F.grading.pc (fun _ => n)

def degreeZero (F : GradedExtension k K L) (A : Subalgebra k L) : Subalgebra k K := A.comap F.embedding

def degreeIdeal (F : GradedExtension k K L) (charts : Set (Subalgebra k L)) (S : Set ℤ) : _root_.Desingularization.LogRegularModels.IdealSheaf k L :=
  fun R => _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ A ∈ charts, R ∈ _root_.Desingularization.LogRegularModels.spec A ∧ f ∈ A ∧ ∃ n ∈ S, f ∈ F.homogeneousPart n}

def sideIdeal (F : GradedExtension k K L) (charts : Set (Subalgebra k L)) (s : ℤ) : _root_.Desingularization.LogRegularModels.IdealSheaf k L := F.degreeIdeal charts {n | 0 < s * n}

def weightIdeal (F : GradedExtension k K L) (charts : Set (Subalgebra k L)) (l : ℤ) : _root_.Desingularization.LogRegularModels.IdealSheaf k L := F.degreeIdeal charts {l}

def side (F : GradedExtension k K L) (charts : Set (Subalgebra k L)) (B : _root_.Desingularization.LogRegularModels.Model k L) (s : ℤ) : _root_.Desingularization.LogRegularModels.Model k L :=
  {R | R ∈ B ∧ (1 : L) ∈ F.sideIdeal charts s R}

def pullbackIdeal (F : GradedExtension k K L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) : _root_.Desingularization.LogRegularModels.IdealSheaf k L := fun R => _root_.Desingularization.LogRegularModels.spanIn R (F.embedding '' _root_.Desingularization.LogRegularModels.pullback Y I (F.degreeZero R))

def IsCover (F : GradedExtension k K L) (B : _root_.Desingularization.LogRegularModels.Model k L) (W : _root_.Desingularization.LogRegularModels.Model k K) (charts : Set (Subalgebra k L)) : Prop :=
  charts.Finite ∧ (∀ A ∈ charts, Desingularization.LogRegularModels.IsAffineChart A ∧ F.grading.IsInvariant A ∧ Desingularization.LogRegularModels.IsAffineChart (F.degreeZero A)) ∧
    B = ⋃ A ∈ charts, _root_.Desingularization.LogRegularModels.spec A ∧ W = ⋃ A ∈ charts, _root_.Desingularization.LogRegularModels.spec (F.degreeZero A) ∧
    (∀ A ∈ charts, ∀ A' ∈ charts, ∀ R ∈ _root_.Desingularization.LogRegularModels.spec A, R ∈ _root_.Desingularization.LogRegularModels.spec A' → ∀ n : ℤ,
      _root_.Desingularization.LogRegularModels.spanIn R {f | f ∈ A ∧ f ∈ F.homogeneousPart n} = _root_.Desingularization.LogRegularModels.spanIn R {f | f ∈ A' ∧ f ∈ F.homogeneousPart n}) ∧
    ∀ A ∈ charts, ∀ R ∈ B, F.degreeZero A ≤ F.degreeZero R → R ∈ _root_.Desingularization.LogRegularModels.spec A

end GradedExtension

def weightIdeal (F : GradedExtension k K L) (charts : Set (Subalgebra k L)) (l : ℤ) : _root_.Desingularization.LogRegularModels.IdealSheaf k K :=
  fun R0 => _root_.Desingularization.LogRegularModels.spanIn R0 {g | ∃ A ∈ charts, R0 ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero A) ∧
    F.embedding g * F.gradingElement ^ l ∈ Algebra.adjoin k ((F.embedding '' (R0 : Set K)) ∪ (A : Set L))}

def idealProduct (a : ℤ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (S : Finset ℤ) : _root_.Desingularization.LogRegularModels.IdealSheaf k K :=
  fun R => _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ g : ℤ → K, (∀ l ∈ S, g l ∈ a l R) ∧ f = ∏ l ∈ S, g l}

noncomputable def weightRange (N' : ℕ) : Finset ℤ := (Finset.Icc (-(N' : ℤ)) N').erase 0

def wallDivisorIdeal (F : GradedExtension k K L) (charts : Set (Subalgebra k L)) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k L) : _root_.Desingularization.LogRegularModels.IdealSheaf k K :=
  fun R0 => {g | g ∈ R0 ∧ ∀ A ∈ charts, R0 ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero A) → ∀ R' ∈ _root_.Desingularization.LogRegularModels.spec A, R0 ≤ F.degreeZero R' → F.embedding g ∈ _root_.Desingularization.LogRegularModels.radical R' (D R')}

def weightedWallDivisorIdeal (F : GradedExtension k K L) (charts : Set (Subalgebra k L)) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k L) (N' : ℕ) : _root_.Desingularization.LogRegularModels.IdealSheaf k K :=
  fun R0 => _root_.Desingularization.LogRegularModels.spanIn R0 {f | ∃ a ∈ wallDivisorIdeal F charts D R0, ∃ b ∈ idealProduct (weightIdeal F charts) (weightRange N') R0, f = a * b}

structure Chamber (F : GradedExtension k K L) where
  base : _root_.Desingularization.LogRegularModels.Model k L
  boundary : _root_.Desingularization.LogRegularModels.IdealSheaf k L
  space : _root_.Desingularization.LogRegularModels.Model k K
  charts : Set (Subalgebra k L)
  cover : F.IsCover base space charts
  exists_homogeneous_unit : ∀ A ∈ charts, ∃ h ∈ A, h ≠ 0 ∧ h⁻¹ ∈ A ∧ ∃ n : ℤ, n ≠ 0 ∧ h ∈ F.homogeneousPart n
  isVariety_base : _root_.Desingularization.LogRegularModels.IsNormalVariety base
  isVariety_space : _root_.Desingularization.LogRegularModels.IsNormalVariety space
  invariant_base : F.grading.IsCoveredByInvariantCharts base
  isIdeal_boundary : _root_.Desingularization.LogRegularModels.IsCoherentIdeal base boundary
  invariant_boundary : F.grading.IsInvariantIdeal base boundary
  snc_boundary : ∀ R ∈ base, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings boundary R
  exists_degree_one_unit_of_boundary : ∀ R ∈ base, (1 : L) ∈ boundary R → ∃ t ∈ F.homogeneousPart 1, _root_.Desingularization.LogRegularModels.IsUnitIn R t

structure Wall (F : GradedExtension k K L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) where
  base : _root_.Desingularization.LogRegularModels.Model k L
  boundary : _root_.Desingularization.LogRegularModels.IdealSheaf k L
  space : _root_.Desingularization.LogRegularModels.Model k K
  charts : Set (Subalgebra k L)
  minus : Chamber F
  plus : Chamber F
  cover : F.IsCover base space charts
  isVariety_base : _root_.Desingularization.LogRegularModels.IsNormalVariety base
  isVariety_space : _root_.Desingularization.LogRegularModels.IsNormalVariety space
  invariant_base : F.grading.IsCoveredByInvariantCharts base
  isIdeal_boundary : _root_.Desingularization.LogRegularModels.IsCoherentIdeal base boundary
  invariant_boundary : F.grading.IsInvariantIdeal base boundary
  snc_boundary : ∀ R ∈ base, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings boundary R
  minus_base_eq : minus.base = F.side charts base (-1)
  plus_base_eq : plus.base = F.side charts base 1
  minus_boundary_eq : minus.boundary = boundary
  plus_boundary_eq : plus.boundary = boundary
  boundary_and_unit_of_pull : ∀ R ∈ base, (1 : L) ∈ F.pullbackIdeal Y I R → (1 : L) ∈ boundary R ∧ ∃ t ∈ F.homogeneousPart 1, _root_.Desingularization.LogRegularModels.IsUnitIn R t
  exists_degree_one_unit_of_boundary : ∀ R ∈ base, (1 : L) ∈ boundary R → ∃ t ∈ F.homogeneousPart 1, _root_.Desingularization.LogRegularModels.IsUnitIn R t
  weightBound : ℕ
  weightBound_pos : 0 < weightBound
  weightBound_kills : ∀ A ∈ minus.charts ∪ plus.charts, ∃ h ∈ A, h ≠ 0 ∧ h⁻¹ ∈ A ∧ h ∈ F.homogeneousPart weightBound
  weightBound_side : (∀ R ∈ plus.base, (1 : L) ∈ F.weightIdeal charts weightBound R) ∧ ∀ R ∈ minus.base, (1 : L) ∈ F.weightIdeal charts (-(weightBound : ℤ)) R
  plus_space : plus.space = _root_.Desingularization.LogRegularModels.normalizedBlowup space (weightIdeal F charts weightBound)
  minus_space : minus.space = _root_.Desingularization.LogRegularModels.normalizedBlowup space (weightIdeal F charts (-(weightBound : ℤ)))
  weightIdeal_ne_zero : ∀ l : ℤ, ∀ R0 ∈ space, ∃ f ∈ weightIdeal F charts l R0, f ≠ 0
  weight_product_off_locus : ∀ l : ℤ, ∀ R0 ∈ space, (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback Y I R0 → (1 : K) ∈ weightIdeal F charts l R0
  isModel : IsModel Y I space
  isModel_minus : IsModel Y I minus.space
  isModel_plus : IsModel Y I plus.space

structure ToricChart (k K : Type u) [Field k] [Field K] [Algebra k K] where
  center : Subalgebra k K
  dim : ℕ
  numBoundaryCoords : ℕ
  numPolynomialCoords : ℕ
  numBoundaryCoords_le : numBoundaryCoords ≤ numPolynomialCoords
  hv : numPolynomialCoords ≤ dim
  coordWeight : Fin dim → ℤ
  monomialHom : Multiplicative (Fin dim → ℤ) →* Kˣ

namespace ToricChart
variable (C : ToricChart k K)

def weightHom : (Fin C.dim → ℤ) →+ ℤ where
  toFun m := ∑ j, C.coordWeight j * m j
  map_zero' := by simp
  map_add' a b := by simp [mul_add, Finset.sum_add_distrib]

def weight (m : Fin C.dim → ℤ) : ℤ := C.weightHom m

def exponentCone : Set (Fin C.dim → ℤ) := {m | ∀ j : Fin C.dim, (j : ℕ) < C.numPolynomialCoords → 0 ≤ m j}

def zeroWeightCone : Set (Fin C.dim → ℤ) := {m | m ∈ C.exponentCone ∧ C.weight m = 0}

def monomial (m : Fin C.dim → ℤ) : K := ((C.monomialHom (Multiplicative.ofAdd m) : Kˣ) : K)

def adjoinMonomials (Q : Set (Fin C.dim → ℤ)) : Subalgebra k K := Algebra.adjoin k ((C.center : Set K) ∪ C.monomial '' Q)

def SpansWeightIdeals {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (F : GradedExtension k K L) (Wd : Wall F Y I) (R0 : Subalgebra k K) : Prop :=
  ∀ l : ℤ, weightIdeal F Wd.charts l R0 = _root_.Desingularization.LogRegularModels.spanIn R0 (C.monomial '' {m | m ∈ C.exponentCone ∧ C.weight m = l})

def BoundaryMonomialAt {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (F : GradedExtension k K L) (Wd : Wall F Y I) (R0 : Subalgebra k K) : Prop :=
  ∀ A ∈ Wd.charts, R0 ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero A) → ∀ R ∈ _root_.Desingularization.LogRegularModels.spec A, R0 ≤ F.degreeZero R →
    _root_.Desingularization.LogRegularModels.radical R (Wd.boundary R) = _root_.Desingularization.LogRegularModels.radical R {(∏ j ∈ Finset.univ.filter (fun j : Fin C.dim => (j : ℕ) < C.numBoundaryCoords),
      F.embedding (C.monomial (Pi.single j 1)) * F.gradingElement ^ C.coordWeight j)}

def WeightsAdmissible : Prop := (∀ j : Fin C.dim, C.numBoundaryCoords ≤ (j : ℕ) → (j : ℕ) < C.numPolynomialCoords → C.coordWeight j ≠ 0) ∧ (∃ m, C.weight m = 1) ∧
  (∀ j : Fin C.dim, C.numBoundaryCoords ≤ (j : ℕ) → (j : ℕ) < C.numPolynomialCoords → ∀ m : Fin C.dim → ℤ, (∀ i : Fin C.dim, (i : ℕ) < C.numPolynomialCoords → m i = 0) →
    C.weight m ≠ C.coordWeight j) ∧ C.dim ≤ C.numPolynomialCoords + 1 ∧ ∀ j : Fin C.dim, C.numPolynomialCoords ≤ (j : ℕ) → C.coordWeight j ≠ 0

def IsNormalized (N' : ℕ) : Prop :=
  (∀ j, |C.coordWeight j| ≤ N') ∧ C.dim ≤ C.numPolynomialCoords + 1 ∧
  ∀ j : Fin C.dim, C.numPolynomialCoords ≤ (j : ℕ) → C.coordWeight j ≠ 0 ∧ ∀ j' : Fin C.dim, (j' : ℕ) < C.numPolynomialCoords → 0 ≤ C.coordWeight j' ∧ C.coordWeight j' < |C.coordWeight j|

def IsSmoothAt (R0 : Subalgebra k K) : Prop :=
  ∃ (A0 : Subalgebra k K) (d : ℕ) (W : Fin d → K), Desingularization.LogRegularModels.IsAffineChart A0 ∧ R0 ∈ _root_.Desingularization.LogRegularModels.spec A0 ∧
    Desingularization.SemistableReduction.BallFamilies.IsCharacterSystem k (fun m : C.weightHom.ker => C.monomial m) W ∧
    Desingularization.SemistableReduction.BallFamilies.IsFormallyUnramifiedInclusion (Desingularization.SemistableReduction.BallFamilies.monoidSubalgebra k (fun m : C.weightHom.ker => C.monomial m) {m | (m : Fin C.dim → ℤ) ∈ C.exponentCone} W) A0

def IsChartAt {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (F : GradedExtension k K L) (Wd : Wall F Y I) (R0 : Subalgebra k K) : Prop :=
  C.center = R0 ∧ C.SpansWeightIdeals F Wd R0 ∧ C.BoundaryMonomialAt F Wd R0 ∧ C.WeightsAdmissible ∧ C.IsSmoothAt R0

def boundaryExponents (Q : Set (Fin C.dim → ℤ)) : Set (Fin C.dim → ℤ) :=
  {m | m ∈ Q ∧ C.weight m = 0 ∧ ∀ i : Fin C.dim, (i : ℕ) < C.numBoundaryCoords → 0 < m i}

def weightProductExponents (Q : Set (Fin C.dim → ℤ)) (S : Finset ℤ) : Set (Fin C.dim → ℤ) :=
  {m | ∃ g : ℤ → (Fin C.dim → ℤ), (∀ l ∈ S, g l ∈ Q ∧ C.weight (g l) = l) ∧ m = ∑ l ∈ S, g l}

def boundaryExponentsOff (Q : Set (Fin C.dim → ℤ)) (Inv : Finset (Fin C.dim)) : Set (Fin C.dim → ℤ) :=
  {m | m ∈ Q ∧ C.weight m = 0 ∧ ∀ i : Fin C.dim, (i : ℕ) < C.numBoundaryCoords → i ∉ Inv → 0 < m i}

def boundaryWeightProductExponentsOff (Q : Set (Fin C.dim → ℤ)) (Inv : Finset (Fin C.dim)) (S : Finset ℤ) : Set (Fin C.dim → ℤ) :=
  {m | ∃ m₁ ∈ C.boundaryExponentsOff Q Inv, ∃ m₂ ∈ C.weightProductExponents Q S, m = m₁ + m₂}

def boundaryWeightProductExponents (Q : Set (Fin C.dim → ℤ)) (S : Finset ℤ) : Set (Fin C.dim → ℤ) :=
  {m | ∃ m₁ ∈ C.boundaryExponents Q, ∃ m₂ ∈ C.weightProductExponents Q S, m = m₁ + m₂}

end ToricChart

def NormalizedChartsExist : Prop := ∀ {k K L : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K] [Field L] [Algebra k L]
  (F : GradedExtension k K L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (Wd : Wall F Y I), ∃ N' : ℕ, ∀ R0 ∈ Wd.space,
    ∃ C : ToricChart k K, C.IsChartAt F Wd R0 ∧ C.IsNormalized N'

structure ToricPoint (C : ToricChart k K) (R : Subalgebra k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) where
  faceMonoid : AddSubmonoid (Fin C.dim → ℤ)
  freeCoords : Finset (Fin C.dim)
  freeGenerator : Fin C.dim → (Fin C.dim → ℤ)
  faceMonoid_fg : faceMonoid.FG
  faceMonoid_saturated : ∀ a, ∀ m : ℕ, 0 < m → m • a ∈ faceMonoid → a ∈ faceMonoid
  weight_eq_zero_of_mem : ∀ q ∈ faceMonoid, C.weight q = 0
  zeroWeightCone_subset : C.zeroWeightCone ⊆ ((faceMonoid ⊔ AddSubmonoid.closure (freeGenerator '' (freeCoords : Set (Fin C.dim)))) : AddSubmonoid (Fin C.dim → ℤ))
  freeCoords_range : ∀ j ∈ freeCoords, C.numBoundaryCoords ≤ (j : ℕ) ∧ (j : ℕ) < C.numPolynomialCoords
  freeGenerator_spec : ∀ j ∈ freeCoords, C.weight (freeGenerator j) = 0 ∧ freeGenerator j j = 1 ∧ ∀ j' ∈ freeCoords, j' ≠ j → freeGenerator j j' = 0
  faceMonoid_apply_freeCoords : ∀ q ∈ faceMonoid, ∀ j ∈ freeCoords, q j = 0
  mem_spec : R ∈ _root_.Desingularization.LogRegularModels.spec (C.adjoinMonomials ((faceMonoid ⊔ AddSubmonoid.closure (freeGenerator '' (freeCoords : Set (Fin C.dim))) : AddSubmonoid (Fin C.dim → ℤ)) :
    Set (Fin C.dim → ℤ)))
  not_isUnitIn_freeGenerator : ∀ j ∈ freeCoords, ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R (C.monomial (freeGenerator j))
  neg_mem_of_isUnitIn : ∀ q ∈ faceMonoid, _root_.Desingularization.LogRegularModels.IsUnitIn R (C.monomial q) → -q ∈ faceMonoid
  boundary_radical : ∃ a₀ ∈ faceMonoid, (∀ a ∈ faceMonoid, ∃ N : ℕ, N • a₀ - a ∈ faceMonoid) ∧ _root_.Desingularization.LogRegularModels.radical R (D R) = _root_.Desingularization.LogRegularModels.radical R {C.monomial a₀}
  valuation_condition : ∀ ν : (Fin C.dim → ℤ) →+ ℤ, (∀ q ∈ faceMonoid, 0 ≤ ν q) → (∀ q ∈ faceMonoid, _root_.Desingularization.LogRegularModels.IsUnitIn R (C.monomial q) → ν q = 0) →
    (∀ j ∈ freeCoords, ν (freeGenerator j) = 0) → ∀ j : Fin C.dim, C.numBoundaryCoords ≤ (j : ℕ) → (j : ℕ) < C.numPolynomialCoords →
      ∀ m ∈ C.exponentCone, C.weight m = C.coordWeight j → 0 ≤ ν (m - Pi.single j 1)

def IsChamberResolution (F : GradedExtension k K L) (C : Chamber F) (X : _root_.Desingularization.LogRegularModels.Model k K) (Dr : _root_.Desingularization.LogRegularModels.IdealSheaf k K) : Prop :=
  _root_.Desingularization.LogRegularModels.IsNormalVariety X ∧ _root_.Desingularization.LogRegularModels.IsCoherentIdeal X Dr ∧ (∀ R ∈ X, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings Dr R) ∧ (∀ R ∈ X, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt Dr R) ∧
  (∃ J : _root_.Desingularization.LogRegularModels.IdealSheaf k K, _root_.Desingularization.LogRegularModels.IsCoherentIdeal C.space J ∧ X = _root_.Desingularization.LogRegularModels.normalizedBlowup C.space J ∧
    ∀ R0 ∈ C.space, (∀ A ∈ C.charts, R0 ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero A) → ∀ R ∈ _root_.Desingularization.LogRegularModels.spec A, R0 ≤ F.degreeZero R → (1 : L) ∈ C.boundary R) → (1 : K) ∈ J R0) ∧
  ((∀ A ∈ C.charts, ∃ t ∈ A, t ≠ 0 ∧ t⁻¹ ∈ A ∧ t ∈ F.homogeneousPart 1) → X = C.space) ∧
  ∀ (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (Wd : Wall F Y I), (Wd.minus = C ∨ Wd.plus = C) →
    ∀ R ∈ X, ∀ R0 ∈ Wd.space, _root_.Desingularization.LogRegularModels.Dominates R R0 → ∀ Ch : ToricChart k K, Ch.IsChartAt F Wd R0 →
      ∃ T : ToricPoint Ch R Dr, (∃ (a b : ℕ)
        (e : AddSubgroup.closure (T.faceMonoid : Set (Fin Ch.dim → ℤ)) ≃+ (Fin a → ℤ) × (Fin b → ℤ)),
        ∀ q : AddSubgroup.closure (T.faceMonoid : Set (Fin Ch.dim → ℤ)), (q : Fin Ch.dim → ℤ) ∈ T.faceMonoid ↔ ∀ i, 0 ≤ (e q).1 i) ∧
      ∀ s : ℤ, (s = 1 ∧ Wd.plus = C ∨ s = -1 ∧ Wd.minus = C) →
      ∃ κ : Fin Ch.dim → ℤ, Ch.weight κ = Wd.weightBound ∧ (∀ j ∈ T.freeCoords, κ j = 0) ∧
        (∀ e ∈ Ch.exponentCone, Wd.weightBound • e - Ch.weight e • κ ∈ (T.faceMonoid ⊔ AddSubmonoid.closure (T.freeGenerator '' (T.freeCoords : Set (Fin Ch.dim))))) ∧
        (∃ j0 : Fin Ch.dim, ((j0 : ℕ) < Ch.numPolynomialCoords ∧ 0 < s * Ch.coordWeight j0 ∨ Ch.numPolynomialCoords ≤ (j0 : ℕ)) ∧
          _root_.Desingularization.LogRegularModels.IsUnitIn R (Ch.monomial (Wd.weightBound • Pi.single j0 1 - Ch.coordWeight j0 • κ))) ∧
        _root_.Desingularization.LogRegularModels.pullback Wd.space (weightIdeal F Wd.charts (s * Wd.weightBound)) R = _root_.Desingularization.LogRegularModels.spanIn R {Ch.monomial (s • κ)} ∧
        ((∀ A ∈ Wd.charts, ∀ R' ∈ _root_.Desingularization.LogRegularModels.spec A, R0 ≤ F.degreeZero R' → (1 : L) ∈ Wd.boundary R') → (1 : K) ∈ Dr R)

def ChamberResolutionExists' : Prop := ∀ {k K L : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K] [Field L]
  [Algebra k L] (F : GradedExtension k K L) (C : Chamber F),
  (∃ (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (Wd : Wall F Y I), Wd.minus = C ∨ Wd.plus = C) → ∃ X Dr, IsChamberResolution F C X Dr

noncomputable def weightedModel {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (F : GradedExtension k K L) (Wd : Wall F Y I) (N' : ℕ) : _root_.Desingularization.LogRegularModels.Model k K :=
  _root_.Desingularization.LogRegularModels.normalizedBlowup Wd.space (idealProduct (weightIdeal F Wd.charts) (weightRange N'))

def IsWeightedModelData {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (F : GradedExtension k K L) (Wd : Wall F Y I) (N' : ℕ) (Dt : _root_.Desingularization.LogRegularModels.IdealSheaf k K) : Prop :=
  _root_.Desingularization.LogRegularModels.IsNormalVariety (weightedModel F Wd N') ∧ _root_.Desingularization.LogRegularModels.IsCoherentIdeal (weightedModel F Wd N') Dt ∧ (∀ R ∈ weightedModel F Wd N', _root_.Desingularization.LogRegularModels.IsLogRegular Dt R) ∧
  Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem Wd.space (_root_.Desingularization.LogRegularModels.pullback Y I) (idealProduct (weightIdeal F Wd.charts) (weightRange N')) ∧
  IsModel Y I (weightedModel F Wd N') ∧ (∀ R ∈ weightedModel F Wd N', (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback Y I R → (1 : K) ∈ Dt R) ∧
  _root_.Desingularization.LogRegularModels.IsCoherentIdeal Wd.space (weightedWallDivisorIdeal F Wd.charts Wd.boundary N') ∧ _root_.Desingularization.LogRegularModels.IsCoherentIdeal Wd.space (idealProduct (weightIdeal F Wd.charts) (weightRange N')) ∧
  (∀ R ∈ weightedModel F Wd N', _root_.Desingularization.LogRegularModels.radical R (Dt R) = _root_.Desingularization.LogRegularModels.radical R (_root_.Desingularization.LogRegularModels.pullback Wd.space (weightedWallDivisorIdeal F Wd.charts Wd.boundary N') R)) ∧
  ∀ R ∈ weightedModel F Wd N', ∀ R0 ∈ Wd.space, _root_.Desingularization.LogRegularModels.Dominates R R0 → ∀ Ch : ToricChart k K, Ch.IsChartAt F Wd R0 → Ch.IsNormalized N' →
    _root_.Desingularization.LogRegularModels.radical R (Dt R) = _root_.Desingularization.LogRegularModels.radical R (Ch.monomial '' Ch.boundaryWeightProductExponents Ch.exponentCone (weightRange N')) ∧
    ∀ (g : ℤ → (Fin Ch.dim → ℤ)) (κ : Fin Ch.dim → (Fin Ch.dim → ℤ)) (lj : Fin Ch.dim → ℤ),
      (∀ l ∈ weightRange N', g l ∈ Ch.exponentCone ∧ Ch.weight (g l) = l ∧
        _root_.Desingularization.LogRegularModels.pullback Wd.space (weightIdeal F Wd.charts l) R = _root_.Desingularization.LogRegularModels.spanIn R {Ch.monomial (g l)}) →
      (∀ j : Fin Ch.dim, Ch.numBoundaryCoords ≤ (j : ℕ) → (j : ℕ) < Ch.numPolynomialCoords → lj j ∈ weightRange N' ∧
        (∀ i : Fin Ch.dim, (i : ℕ) < Ch.numPolynomialCoords → κ j i = 0) ∧ Ch.coordWeight j = lj j + Ch.weight (κ j)) →
      ∃ T : ToricPoint Ch R Dt, (∀ j, j ∈ T.freeCoords ↔ Ch.numBoundaryCoords ≤ (j : ℕ) ∧ (j : ℕ) < Ch.numPolynomialCoords ∧
          ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R (Ch.monomial (Pi.single j 1 - κ j - g (lj j)))) ∧
        ∀ j ∈ T.freeCoords, T.freeGenerator j = Pi.single j 1 - κ j - g (lj j)

def WeightedModelExists : Prop := ∀ {k K L : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K] [Field L] [Algebra k L]
  (F : GradedExtension k K L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (Wd : Wall F Y I), _root_.Desingularization.LogRegularModels.IsNormalVariety Y → _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I → ∃ N' : ℕ, 0 < N' ∧ Wd.weightBound ≤ N' ∧
    (∀ R0 ∈ Wd.space, ∃ C : ToricChart k K, C.IsChartAt F Wd R0 ∧ C.IsNormalized N') ∧ ∃ Dt, IsWeightedModelData F Wd N' Dt

def WeightedModelDominatesChambers : Prop := ∀ {k K L : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K] [Field L]
  [Algebra k L] (F : GradedExtension k K L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (Wd : Wall F Y I) (N' : ℕ), Wd.weightBound ≤ N' →
  ∀ R ∈ weightedModel F Wd N', (∃ R' ∈ Wd.plus.space, _root_.Desingularization.LogRegularModels.Dominates R R') ∧ ∃ R' ∈ Wd.minus.space, _root_.Desingularization.LogRegularModels.Dominates R R'

end Desingularization.WeakFactorization
