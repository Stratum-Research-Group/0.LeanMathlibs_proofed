import Mathlib
import Desingularization.NormalizedBlowupModels.ToricLogRegularity
open MvPolynomial

universe u

namespace Desingularization.FunctorialResolution.VectorExtensionGroup

inductive Coordinate (r L : ℕ) : Type
  | linear (a b : Fin r)
  | firstTorus
  | secondTorus
  | translation (l : Fin L)
  deriving DecidableEq

variable {r L : ℕ}

noncomputable def determinant (r L : ℕ) (R : Type*) [CommRing R] : MvPolynomial (Coordinate r L) R :=
  Matrix.det (Matrix.of fun a b : Fin r => (X (Coordinate.linear a b) : MvPolynomial (Coordinate r L) R)) * X Coordinate.firstTorus * X Coordinate.secondTorus

def identityValue {R : Type*} [CommRing R] : Coordinate r L → R
  | .linear a b => if a = b then 1 else 0
  | .firstTorus => 1
  | .secondTorus => 1
  | .translation _ => 0

noncomputable def comultiplication (r L : ℕ) (R : Type*) [CommRing R] :
    MvPolynomial (Coordinate r L) R →ₐ[R] MvPolynomial (Coordinate r L ⊕ Coordinate r L) R :=
  aeval fun x => match x with
    | .linear a b => ∑ c : Fin r, X (Sum.inl (Coordinate.linear a c)) * X (Sum.inr (Coordinate.linear c b))
    | .firstTorus => X (Sum.inl Coordinate.firstTorus) * X (Sum.inr Coordinate.firstTorus)
    | .secondTorus => X (Sum.inl Coordinate.secondTorus) * X (Sum.inr Coordinate.secondTorus)
    | .translation l => X (Sum.inl (Coordinate.translation l))

structure LinearRepresentationData (k : Type u) [Field k] (r L : ℕ) where
  matrix : Fin L → Fin L → MvPolynomial (Coordinate r L) k
  determinantExponent : ℕ
  vars_ne_translation : ∀ l m, ∀ x ∈ (matrix l m).vars, ∀ i, x ≠ Coordinate.translation i
  eval_identity : ∀ l m, eval identityValue (matrix l m) = if l = m then 1 else 0
  comultiplication_eq : ∀ l m, comultiplication r L k (matrix l m) =
    ∑ c, rename Sum.inl (matrix l c) * rename Sum.inr (matrix c m)

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

abbrev FunctionField (r L : ℕ) (K : Type u) [Field K] := FractionRing (MvPolynomial (Coordinate r L) K)

abbrev ProductFunctionField (r L : ℕ) (K : Type u) [Field K] := FractionRing (MvPolynomial (Coordinate r L ⊕ Coordinate r L) K)

noncomputable def multiplicationMap (ρ : LinearRepresentationData k r L) : MvPolynomial (Coordinate r L) K →+* ProductFunctionField r L K :=
  let ι2 := algebraMap (MvPolynomial (Coordinate r L ⊕ Coordinate r L) K) (ProductFunctionField r L K)
  eval₂Hom (algebraMap K (ProductFunctionField r L K)) fun x => match x with
    | .linear a b => ι2 (∑ c : Fin r, X (Sum.inl (Coordinate.linear a c)) * X (Sum.inr (Coordinate.linear c b)))
    | .firstTorus => ι2 (X (Sum.inl Coordinate.firstTorus) * X (Sum.inr Coordinate.firstTorus))
    | .secondTorus => ι2 (X (Sum.inl Coordinate.secondTorus) * X (Sum.inr Coordinate.secondTorus))
    | .translation l => ι2 (X (Sum.inl (Coordinate.translation l))) +
        ∑ m : Fin L, ι2 (rename Sum.inl (map (algebraMap k K) (ρ.matrix l m))) * ι2 (X (Sum.inr (Coordinate.translation m))) /
          ι2 (rename Sum.inl (determinant r L K)) ^ ρ.determinantExponent

noncomputable def toSecondFactor (r L : ℕ) (K : Type u) [Field K] : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K →+* ProductFunctionField r L K :=
  IsFractionRing.map (rename_injective (R := K) (Sum.inr : Coordinate r L → Coordinate r L ⊕ Coordinate r L) Sum.inr_injective)

noncomputable def extendAlongAction (α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) : MvPolynomial (Coordinate r L) K →+* ProductFunctionField r L K :=
  eval₂Hom ((toSecondFactor r L K).comp α.toRingHom) fun x =>
    algebraMap (MvPolynomial (Coordinate r L ⊕ Coordinate r L) K) (ProductFunctionField r L K) (X (Sum.inl x))

structure IsRationalAction (ρ : LinearRepresentationData k r L) (α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) : Prop where
  identity : ∀ f : K, ∃ P Q : MvPolynomial (Coordinate r L) K, eval identityValue Q ≠ 0 ∧
    α f * algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) Q = algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) P ∧ eval identityValue P = f * eval identityValue Q
  associativity : ∀ (f : K) (P Q : MvPolynomial (Coordinate r L) K), Q ≠ 0 → α f * algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) Q = algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) P →
    extendAlongAction α P * multiplicationMap ρ Q = multiplicationMap ρ P * extendAlongAction α Q

noncomputable def coordinateRing (r L : ℕ) (A : Subalgebra k K) : Subalgebra k (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) :=
  Algebra.adjoin k ((algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) '' (A : Set K)) ∪ Set.range (fun x => algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (X x)) ∪
    {(algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (determinant r L K))⁻¹})

noncomputable def localizedCoordinateRing (r L : ℕ) (A : Subalgebra k K) (h : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) : Subalgebra k (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) :=
  Algebra.adjoin k ((coordinateRing r L A : Set (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)) ∪ {h⁻¹})

open Classical in
structure IsChartCover {ι Λ : Type} [Fintype Λ] (α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (A : ι → Subalgebra k K) (ci cj : Λ → ι)
    (h : Λ → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) : Prop where
  mem_coordinateRing : ∀ w, h w ∈ coordinateRing r L (A (ci w))
  partition_unity : ∀ i, ∃ c : Λ → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K, (∀ w, c w ∈ coordinateRing r L (A i)) ∧ ∑ w ∈ Finset.univ.filter (fun w => ci w = i), c w * h w = 1
  action_mem : ∀ w, ∀ f ∈ A (cj w), α f ∈ localizedCoordinateRing r L (A (ci w)) (h w)

noncomputable def restrictToTorus (r L : ℕ) (K : Type u) [Field K] :
    MvPolynomial (Coordinate r L) K →+* FractionRing (MvPolynomial (Fin (r + 2)) K) :=
  let ιT := algebraMap (MvPolynomial (Fin (r + 2)) K) (FractionRing (MvPolynomial (Fin (r + 2)) K))
  eval₂Hom (algebraMap K _) fun x => match x with
    | .linear a b => if a = b then ιT (X (Fin.castAdd 2 a)) else 0
    | .firstTorus => ιT (X (Fin.natAdd r (0 : Fin 2)))
    | .secondTorus => ιT (X (Fin.natAdd r (1 : Fin 2)))
    | .translation _ => 0

def IsWeightVector (α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (l : Fin (r + 2) → ℤ) (f : K) : Prop :=
  ∃ P Q : MvPolynomial (Coordinate r L) K, restrictToTorus r L K Q ≠ 0 ∧ α f * algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) Q = algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) P ∧
    restrictToTorus r L K P = algebraMap K _ f * (∏ i, (algebraMap (MvPolynomial (Fin (r + 2)) K) (FractionRing (MvPolynomial (Fin (r + 2)) K)) (X i)) ^ (l i)) *
      restrictToTorus r L K Q

end Desingularization.FunctorialResolution.VectorExtensionGroup
