import Mathlib
import Foliation.Statement.CurvesReduction
import Foliation.Statement.LogCanonicalModification
import Foliation.Statement.EquivariantResolutionHypothesis

open AlgebraicGeometry CategoryTheory

universe u

namespace Foliation.Curves.GaloisCharts

open Statement CompleteModels

noncomputable def stalkImage {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] (x : X) : Set X.functionField :=
  Set.range (algebraMap (X.presheaf.stalk x) X.functionField)

def HasLogCanonicalOrbifoldCharts {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsIntegral X]
    (D : letI := functionFieldAlgebra f; Derivation k X.functionField X.functionField)
    {W : Scheme.{u}} (π : W ⟶ X) : Prop :=
  letI := functionFieldAlgebra f
  ∃ (ι : Type u) (_ : Finite ι) (B : ι → Type u) (_ : ∀ i, CommRing (B i)) (_ : ∀ i, IsDomain (B i))
    (_ : ∀ i, Algebra k (B i)) (G : ι → Type u) (_ : ∀ i, CommGroup (G i)) (_ : ∀ i, Finite (G i))
    (_ : ∀ i, MulSemiringAction (G i) (B i)) (_ : ∀ i, SMulCommClass (G i) k (B i))
    (e : ∀ i, Spec (.of (FixedPoints.subring (B i) (G i))) ⟶ W),
    (∀ i, Etale (e i)) ∧ (∀ w : W, ∃ i, w ∈ Set.range ⇑(e i)) ∧
    ∀ i, Algebra.Smooth k (B i) ∧ Algebra.FiniteType k (B i) ∧
      let φ : Spec (.of (B i)) ⟶ X :=
        Spec.map (CommRingCat.ofHom (FixedPoints.subring (B i) (G i)).subtype) ≫ e i ≫ π
      φ ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (B i))) ∧
      letI := specFunctionFieldAlgebra (B i)
      letI := specFunctionFieldKAlgebra k (B i)
      ∃ (ιK : X.functionField →+* (Spec (.of (B i))).functionField)
        (Dt : Derivation k (Spec (.of (B i))).functionField (Spec (.of (B i))).functionField)
        (θ : Derivation k (B i) (B i)),
        (∀ (U : X.Opens) [Nonempty U] [Nonempty (φ ⁻¹ᵁ U)] (s : Γ(X, U)),
           ιK (X.germToFunctionField U s) = (Spec (.of (B i))).germToFunctionField (φ ⁻¹ᵁ U) (φ.app U s)) ∧
        (∀ a, Dt (ιK a) = ιK (D a)) ∧
        GeneratesSaturation Dt θ ∧
        ∀ p : Ideal (B i), p.IsMaximal → LogCanonicalAt θ p

def FoliationByCurvesReductionOfSmooth : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsIntegral X] [IsProper f],
  Smooth f →
  letI := functionFieldAlgebra f
  ∀ D : Derivation k X.functionField X.functionField, D ≠ 0 →
  ∃ (W : Scheme.{u}) (π : W ⟶ X) (V : X.Opens),
    IsProper π ∧ (V : Set X).Nonempty ∧ IsIso (π ∣_ V) ∧ Dense ((⇑π) ⁻¹' (V : Set X)) ∧
    (∀ x : X, IsClosed ({x} : Set X) → FoliationLogCanonicalAt f D x → x ∈ V) ∧
    HasLogCanonicalOrbifoldCharts f D π

def ReductionToSmoothSuffices : Prop :=
  FoliationByCurvesReductionOfSmooth.{u} → FoliationByCurvesReduction.{u}

def ExistsCompleteModelOfProperScheme : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsIntegral X] [IsProper f],
  letI := functionFieldAlgebra f
  ∃ (s : ℕ) (A : Fin s → Subalgebra k X.functionField),
    IsCompleteModel k A ∧
    (∀ R : Subalgebra k X.functionField,
      IsLocalRingOfModel k A R ↔ ∃ x : X, (R : Set X.functionField) = stalkImage x) ∧
    (Smooth f → IsSmoothModel k A ∧ ∀ j, Algebra.Smooth k (A j))

def LogCanonicalAtImpliesInLcLocus : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsIntegral X],
  letI := functionFieldAlgebra f
  ∀ D : Derivation k X.functionField X.functionField, D ≠ 0 →
  ∀ (x : X) (R : Subalgebra k X.functionField), (R : Set X.functionField) = stalkImage x →
    FoliationLogCanonicalAt f D x → InLogCanonicalLocus k D R

def ExistsLogCanonicalOrbifoldChartModel : Prop :=
  EquivariantResolutionExists.{u} →
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K), D ≠ 0 →
  ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k K), IsCompleteModel k AX → IsSmoothModel k AX →
    (∀ j, Algebra.Smooth k (AX j)) →
  ∀ (sW : ℕ) (AW : Fin sW → Subalgebra k K), IsLogCanonicalModification k D AW AX →
  ∃ (s2 : ℕ) (A2 : Fin s2 → Subalgebra k K),
    IsCompleteModel k A2 ∧ ModelDominates k A2 AW ∧ IsIsoOverLogCanonicalLocus k D A2 AX ∧
    ∃ (ι : Type u) (_ : Finite ι) (j : ι → Fin s2) (B : ι → Type u) (_ : ∀ i, CommRing (B i))
      (_ : ∀ i, IsDomain (B i)) (_ : ∀ i, Algebra k (B i)) (G : ι → Type u) (_ : ∀ i, CommGroup (G i))
      (_ : ∀ i, Finite (G i)) (_ : ∀ i, MulSemiringAction (G i) (B i)) (_ : ∀ i, SMulCommClass (G i) k (B i))
      (ψ : ∀ i, A2 (j i) →+* FixedPoints.subring (B i) (G i)),
      (∀ i, (ψ i).Etale) ∧
      (∀ i (c : k), ((ψ i (algebraMap k (A2 (j i)) c) : FixedPoints.subring (B i) (G i)) : B i) =
        algebraMap k (B i) c) ∧
      (∀ R : Subalgebra k K, IsLocalRingOfModel k A2 R →
        ∃ i, ∃ Q : Ideal (FixedPoints.subring (B i) (G i)), Q.IsPrime ∧
          (R : Set K) = localizationSet k (A2 (j i)) (Q.comap (ψ i))) ∧
      ∀ i, Algebra.Smooth k (B i) ∧ Algebra.FiniteType k (B i) ∧
        letI := specFunctionFieldAlgebra (B i)
        letI := specFunctionFieldKAlgebra k (B i)
        ∃ (κ : K →+* (Spec (.of (B i))).functionField)
          (Dt : Derivation k (Spec (.of (B i))).functionField (Spec (.of (B i))).functionField)
          (θ : Derivation k (B i) (B i)),
          (∀ a : A2 (j i), κ (a : K) =
            algebraMap (B i) (Spec (.of (B i))).functionField
              ((ψ i a : FixedPoints.subring (B i) (G i)) : B i)) ∧
          (∀ a, Dt (κ a) = κ (D a)) ∧
          GeneratesSaturation Dt θ ∧
          ∀ p : Ideal (B i), p.IsMaximal → LogCanonicalAt θ p

def ExistsSchemeOfCompleteModel : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsIntegral X] [IsProper f],
  letI := functionFieldAlgebra f
  ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k X.functionField),
    (∀ R : Subalgebra k X.functionField,
      IsLocalRingOfModel k AX R ↔ ∃ x : X, (R : Set X.functionField) = stalkImage x) →
  ∀ (sW : ℕ) (AW : Fin sW → Subalgebra k X.functionField), IsCompleteModel k AW → ModelDominates k AW AX →
  ∃ (W : Scheme.{u}) (π : W ⟶ X) (ιW : ∀ j, Spec (.of (AW j)) ⟶ W) (V : X.Opens),
    IsProper π ∧ (∀ j, IsOpenImmersion (ιW j)) ∧ (∀ w : W, ∃ j, w ∈ Set.range ⇑(ιW j)) ∧
    (∀ (j j' : Fin sW) (y : Spec (.of (AW j))) (y' : Spec (.of (AW j'))),
      localizationSet k (AW j) y.asIdeal = localizationSet k (AW j') y'.asIdeal → ιW j y = ιW j' y') ∧
    (∀ j, ιW j ≫ π ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (AW j)))) ∧
    (∀ j, letI := specFunctionFieldAlgebra (AW j)
      ∃ ε : X.functionField →+* (Spec (.of (AW j))).functionField,
        (∀ a : AW j, ε (a : X.functionField) = algebraMap (AW j) (Spec (.of (AW j))).functionField a) ∧
        ∀ (U : X.Opens) [Nonempty U] [Nonempty ((ιW j ≫ π) ⁻¹ᵁ U)] (s : Γ(X, U)),
          ε (X.germToFunctionField U s) =
            (Spec (.of (AW j))).germToFunctionField ((ιW j ≫ π) ⁻¹ᵁ U) ((ιW j ≫ π).app U s)) ∧
    (V : Set X).Nonempty ∧ IsIso (π ∣_ V) ∧ Dense ((⇑π) ⁻¹' (V : Set X)) ∧
    ∀ x : X,
      (∃ R : Subalgebra k X.functionField, IsLocalRingOfModel k AW R ∧ (R : Set X.functionField) = stalkImage x) →
      (∀ R' : Subalgebra k X.functionField, IsLocalRingOfModel k AW R' →
        RingDominates (stalkImage x) (R' : Set X.functionField) → (R' : Set X.functionField) = stalkImage x) →
      x ∈ V

end Foliation.Curves.GaloisCharts
