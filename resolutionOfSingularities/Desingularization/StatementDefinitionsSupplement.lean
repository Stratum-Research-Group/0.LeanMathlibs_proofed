import Mathlib
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LocalUniformization.ResolutionAndUniformization
import Desingularization.ResolutionByOneBlowup.ResolutionByOneBlowup
import Desingularization.SemistableReduction.ProjectiveResolution.ProjectiveResolutionPrimeChar
import Desingularization.Statements

open AlgebraicGeometry CategoryTheory IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction
attribute [local instance] MvPolynomial.gradedAlgebra

def _root_.Desingularization.IsResolutionIsoOver {W X : Scheme.{u}} (π : W ⟶ X) (U : X.Opens) : Prop :=
  IsIntegral W ∧ (∀ w : W, IsRegularLocalRing (W.presheaf.stalk w)) ∧ IsProper π ∧
    (U : Set X).Nonempty ∧ IsIso (π ∣_ U)

def _root_.Desingularization.IsProjectiveVariety (k : Type u) [Field k] (X : Scheme.{u}) : Prop :=
  IsIntegral X ∧ ∃ (N : ℕ) (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k)),
    IsClosedImmersion i

def _root_.Desingularization.ResolutionIsoOverRegularLocus (k : Type u) [Field k] (n : ℕ) : Prop :=
  ∀ X : Scheme.{u}, IsProjectiveVariety k X → topologicalKrullDim X ≤ n →
    ∃ (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens), IsResolutionIsoOver π U ∧
      ∀ x : X, x ∈ U ↔ IsRegularLocalRing (X.presheaf.stalk x)

def _root_.Desingularization.ResolutionOfSeparatedFiniteTypeSchemes (k : Type u) [Field k] (n : ℕ) : Prop :=
  ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)), IsIntegral X → IsSeparated f →
    LocallyOfFiniteType f → QuasiCompact f → topologicalKrullDim X ≤ n →
    ∃ (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens), IsResolutionIsoOver π U ∧
      ∀ x : X, x ∈ U ↔ IsRegularLocalRing (X.presheaf.stalk x)

section
variable (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K] (v : Valuation K ℝ≥0)

variable {k}

end

def _root_.Desingularization.EmbeddedLocalUniformization (k : Type u) [Field k] (n : ℕ) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (v : Valuation K ℝ≥0), _root_.Desingularization.IsRankOneFunctionFieldValuation k v →
    Algebra.trdeg k K ≤ n → ∀ Ψ : Finset K, 0 ∉ Ψ →
      ∃ (R : Subalgebra k K) (m : ℕ) (z : Fin m → R),
        _root_.Desingularization.IsRegularLocalModel v R z ∧ ∀ ψ ∈ Ψ, _root_.Desingularization.IsUnitTimesMonomial R z ψ

section
variable (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K] (v : Valuation K ℝ≥0)

variable {k}

variable (k)

end

def _root_.Desingularization.ResolutionOfProjectiveVarieties (k : Type u) [Field k] (n : ℕ) : Prop :=
  ∀ X : Scheme.{u}, IsProjectiveVariety k X → topologicalKrullDim X ≤ n →
    ∃ (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens), IsResolutionIsoOver π U
def _root_.Desingularization.EmbeddedLocalUniformizationImpliesResolution : Prop :=
  ∀ (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (n : ℕ),
    EmbeddedLocalUniformization k n → ResolutionIsoOverRegularLocus k n
def _root_.Desingularization.ResolutionInPositiveCharacteristic : Prop :=
  ∀ (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (n : ℕ),
    ResolutionOfProjectiveVarieties k n

end Desingularization.SemistableReduction

open AlgebraicGeometry CategoryTheory
open scoped NNReal
namespace Desingularization.SemistableReduction

def IsStrictNormalCrossingsComplement (W : Scheme.{u}) (V : W.Opens) : Prop :=
  ∀ w : W, ∃ (_ : IsRegularLocalRing (W.presheaf.stalk w)) (m : ℕ) (z : Fin m → W.presheaf.stalk w)
    (S : Finset (Fin m)), Ideal.span (Set.range z) = IsLocalRing.maximalIdeal _ ∧
    ringKrullDim (W.presheaf.stalk w) = m ∧
    ∀ (w' : W) (h : w' ⤳ w), w' ∈ V ↔ IsUnit (W.presheaf.stalkSpecializes h (∏ i ∈ S, z i))

def StrongProjectiveResolutionOfValuedFunctionFields : Prop := _root_.Desingularization.SemistableReduction.ForallFieldOfPrimeChar.{u} fun k _ _ n => _root_.Desingularization.SemistableReduction.HasMonomialChartUniformizationOfTrdegLE k n → ResolutionIsoOverRegularLocus k n

def StrongProjectiveResolutionOfPrimeChar : Prop := _root_.Desingularization.SemistableReduction.ForallFieldOfPrimeChar.{u} fun k _ _ n => ResolutionIsoOverRegularLocus k n

def ValuedFunctionFieldsOfTrdegLE_of_fieldHyp : Prop := _root_.Desingularization.SemistableReduction.ForallFieldOfPrimeChar.{u} fun k _ _ n => EmbeddedLocalUniformization k n → _root_.Desingularization.SemistableReduction.HasMonomialChartUniformizationOfTrdegLE k n
theorem projectiveResolutionOfValuedFunctionFields_of_strong (hA : StrongProjectiveResolutionOfValuedFunctionFields.{u}) (h : ValuedFunctionFieldsOfTrdegLE_of_fieldHyp.{u}) : EmbeddedLocalUniformizationImpliesResolution.{u} :=
  fun k _ _ p _ _ n e => hA k p n (h k p n e)

end Desingularization.SemistableReduction

open AlgebraicGeometry CategoryTheory
namespace Desingularization.SingleBlowup.BlowupResolutions

def ResolutionByOneBlowup : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k))
    [IsIntegral X] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f],
    ∃ (a : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
      _root_.Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π a ∧ (a.support : Set X) ⊆ _root_.Desingularization.SingleBlowup.BlowupResolutions.nonRegularLocus X ∧
      IsIntegral W ∧ (∀ w : W, IsRegularLocalRing (W.presheaf.stalk w)) ∧ IsProper π ∧
      (U : Set X).Nonempty ∧ IsIso (π ∣_ U) ∧ ∀ x : X, x ∈ U ↔ IsRegularLocalRing (X.presheaf.stalk x)

end Desingularization.SingleBlowup.BlowupResolutions

