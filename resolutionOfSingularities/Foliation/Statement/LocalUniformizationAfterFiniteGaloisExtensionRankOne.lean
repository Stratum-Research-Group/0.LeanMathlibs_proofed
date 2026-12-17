import Mathlib

namespace Foliation.Statement.RankOne

universe u

open scoped BigOperators

section Fields

variable {F : Type*} [Field F]

def IsNonunitIn (R : Set F) (x : F) : Prop :=
  x = 0 ∨ x⁻¹ ∉ R

def IsDominatedBy (w : AddValuation F (WithTop ℝ)) (R : Set F) : Prop :=
  ∀ x ∈ R, 0 ≤ w x ∧ (0 < w x ↔ IsNonunitIn R x)

def IsUnitTimesMonomial (S : Set F) {r : ℕ} (x : Fin r → F) (f : F) : Prop :=
  ∃ v ∈ S, v ≠ 0 ∧ v⁻¹ ∈ S ∧ ∃ e : Fin r → ℤ, f = v * ∏ i, x i ^ e i

def IsInInertia {K : Type*} [Field K] [Algebra K F] (S : Set F) (σ : F ≃ₐ[K] F) : Prop :=
  (∀ s, s ∈ S ↔ σ s ∈ S) ∧ ∀ s ∈ S, IsNonunitIn S (σ s - s)

end Fields

section Models

variable (k : Type*) {F : Type*} [Field k] [Field F] [Algebra k F]

def IsProjectiveModel {m : ℕ} (y : Fin (m + 1) → F) : Prop :=
  (∃ i, y i ≠ 0) ∧
    ∀ i, y i ≠ 0 → IntermediateField.adjoin k (Set.range fun j => y j / y i) = ⊤

def affinePiece {m : ℕ} (y : Fin (m + 1) → F) (i : Fin (m + 1)) : Subalgebra k F :=
  Algebra.adjoin k (Set.range fun j => y j / y i)

def IsLocalRingOfModel {m : ℕ} (y : Fin (m + 1) → F) (R : Subalgebra k F) : Prop :=
  ∃ i, y i ≠ 0 ∧ ∃ P : Ideal (affinePiece k y i), P.IsPrime ∧
    (R : Set F) = {z | ∃ a b : affinePiece k y i, b ∉ P ∧ z = (a : F) / (b : F)}

def IsNormalModel {m : ℕ} (y : Fin (m + 1) → F) : Prop :=
  ∀ R : Subalgebra k F, IsLocalRingOfModel k y R → IsIntegrallyClosed R

def IsGaloisStableModel (K : Type*) [Field K] [Algebra K F] {m : ℕ} (y : Fin (m + 1) → F) :
    Prop :=
  ∀ σ : F ≃ₐ[K] F, ∀ R : Subalgebra k F, IsLocalRingOfModel k y R →
    ∃ R' : Subalgebra k F, IsLocalRingOfModel k y R' ∧ (R' : Set F) = σ '' (R : Set F)

def LocalRingDominates {K L : Type*} [Field K] [Field L] [Algebra K L] (R' : Set K)
    (R : Set L) : Prop :=
  ∀ z ∈ R', algebraMap K L z ∈ R ∧ (IsNonunitIn R' z ↔ IsNonunitIn R (algebraMap K L z))

def ModelDominates {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra k K] [Algebra k L]
    {mW mX : ℕ} (yW : Fin (mW + 1) → L) (yX : Fin (mX + 1) → K) : Prop :=
  ∀ R : Subalgebra k L, IsLocalRingOfModel k yW R →
    ∃ R' : Subalgebra k K, IsLocalRingOfModel k yX R' ∧
      LocalRingDominates (R' : Set K) (R : Set L)

end Models

section Derivations

variable (k : Type*) {A : Type*} [CommRing k] [CommRing A] [Algebra k A]

def IsLogarithmicAlong {r : ℕ} (x : Fin r → A) (V : Derivation k A A) : Prop :=
  ∀ i, V (x i) ∈ Ideal.span {x i}

def IsLogCanonical [IsLocalRing A] (V : Derivation k A A) : Prop :=
  (∃ s, V s ∉ IsLocalRing.maximalIdeal A) ∨
    ∀ n : ℕ, ∃ z ∈ IsLocalRing.maximalIdeal A, (⇑V)^[n] z ∉ IsLocalRing.maximalIdeal A ^ 2

end Derivations

def IsUniformizingLocalRing (k K L : Type*) [Field k] [Field K] [Field L] [Algebra k K] [Algebra K L]
    [Algebra k L] (ν : AddValuation K (WithTop ℝ)) (ν' : AddValuation L (WithTop ℝ))
    (D' : Derivation k L L) (Φ : Finset K) (S : Subalgebra k L) : Prop :=
  ∃ (_ : IsRegularLocalRing S) (r c : ℕ) (x' : Fin r → S) (u : Fin c → S),

    Ideal.span (Set.range x' ∪ Set.range u) = IsLocalRing.maximalIdeal S ∧
    (((r + c : ℕ) : ℕ∞) : WithBot ℕ∞) = ringKrullDim S ∧

    (∃ a : Fin r → ℝ, (∀ i, ν' (x' i : L) = ((a i : ℝ) : WithTop ℝ)) ∧
      LinearIndependent ℚ a ∧
      ∀ f : K, f ≠ 0 → ∃ q : Fin r → ℚ, ν f = (((∑ i, (q i : ℝ) * a i) : ℝ) : WithTop ℝ)) ∧

    (∀ σ : L ≃ₐ[K] L, IsInInertia (S : Set L) σ → ∀ i, ∃ ζ : L,
      (∃ N : ℕ, 0 < N ∧ ζ ^ N = 1) ∧ σ (x' i : L) = ζ * (x' i : L)) ∧

    (∀ σ τ : L ≃ₐ[K] L, IsInInertia (S : Set L) σ → IsInInertia (S : Set L) τ →
      (∀ i, σ (x' i : L) = τ (x' i : L)) → σ = τ) ∧

    (∃ h : L, IsUnitTimesMonomial (S : Set L) (fun i => (x' i : L)) h ∧
      ∃ V : Derivation k S S, (∀ s : S, (V s : L) = h * D' (s : L)) ∧
        IsLogarithmicAlong k x' V ∧ IsLogCanonical k V) ∧

    ∀ f ∈ Φ, IsUnitTimesMonomial (S : Set L) (fun i => (x' i : L)) (algebraMap K L f)

def LocalUniformizationAfterFiniteGaloisExtension : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K]
    (D : Derivation k K K), D ≠ 0 →
    ∀ (ν : AddValuation K (WithTop ℝ)),
      (∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0) →
      (∃ f : K, f ≠ 0 ∧ ν f ≠ 0) →
    ∀ (mX : ℕ) (yX : Fin (mX + 1) → K), IsProjectiveModel k yX →
    ∀ (Φ : Finset K), (0 : K) ∉ Φ →
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Algebra k L) (_ : IsScalarTower k K L),
      FiniteDimensional K L ∧ IsGalois K L ∧
      ∃ (ν' : AddValuation L (WithTop ℝ)) (D' : Derivation k L L) (mW : ℕ)
        (yW : Fin (mW + 1) → L),
        (∀ a : K, ν' (algebraMap K L a) = ν a) ∧
        (∀ a : K, D' (algebraMap K L a) = algebraMap K L (D a)) ∧
        IsProjectiveModel k yW ∧ IsNormalModel k yW ∧ IsGaloisStableModel k K yW ∧
        ModelDominates k yW yX ∧
        (∃ S : Subalgebra k L, IsLocalRingOfModel k yW S ∧ IsDominatedBy ν' (S : Set L)) ∧
        ∀ S : Subalgebra k L, IsLocalRingOfModel k yW S → IsDominatedBy ν' (S : Set L) →
          IsUniformizingLocalRing k K L ν ν' D' Φ S

theorem not_isLogCanonical_zero (k : Type*) {A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    [IsLocalRing A] : ¬ IsLogCanonical k (0 : Derivation k A A) := by
  rintro (⟨s, hs⟩ | h)
  · exact hs (by simp)
  · obtain ⟨z, -, hz⟩ := h 1
    exact hz (by simp)

theorem isLogCanonical_of_isUnit (k : Type*) {A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    [IsLocalRing A] (V : Derivation k A A) (s : A) (hs : IsUnit (V s)) : IsLogCanonical k V :=
  Or.inl ⟨s, fun h => (IsLocalRing.mem_maximalIdeal _).mp h hs⟩

theorem isProjectiveModel_self (k : Type*) [Field k] :
    IsProjectiveModel k (fun _ : Fin 1 => (1 : k)) := by
  refine ⟨⟨0, one_ne_zero⟩, fun i _ => ?_⟩
  exact eq_top_iff.mpr fun x _ => IntermediateField.algebraMap_mem _ x

end Foliation.Statement.RankOne
