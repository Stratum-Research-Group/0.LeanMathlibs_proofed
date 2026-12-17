import Mathlib
namespace Foliation.Statement end Foliation.Statement

namespace Foliation.Statement.ProjectiveCoordinates

universe u

section Fields

variable {K : Type*} [Field K]

def IsNonunitIn (R : Set K) (x : K) : Prop :=
  x = 0 ∨ x⁻¹ ∉ R

def RingDominates (R' R : Set K) : Prop :=
  R' ⊆ R ∧ ∀ z ∈ R', (IsNonunitIn R' z ↔ IsNonunitIn R z)

def ValuationDominates (μ : AddValuation K (WithTop ℤ)) (R : Set K) : Prop :=
  ∀ x ∈ R, 0 ≤ μ x ∧ (0 < μ x ↔ IsNonunitIn R x)

def IsNormalizedValuationOf (μ : AddValuation K (WithTop ℤ)) (E : Set K) : Prop :=
  {f : K | 0 ≤ μ f} = E ∧ ∀ n : ℤ, ∃ f : K, μ f = (n : WithTop ℤ)

def OrderOfDerivationLE (μ : AddValuation K (WithTop ℤ)) (θ : K → K) (m : ℕ) (q : WithTop ℤ) : Prop :=
  ∃ f : K, f ≠ 0 ∧ m • μ (θ f) ≤ m • μ f + q

def OrderOfDerivationEq (μ : AddValuation K (WithTop ℤ)) (θ : K → K) (m : ℕ) (q : WithTop ℤ) : Prop :=
  (∀ f : K, f ≠ 0 → m • μ f + q ≤ m • μ (θ f)) ∧ ∃ f : K, f ≠ 0 ∧ m • μ (θ f) = m • μ f + q

end Fields

section Models

variable (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K]

def IsProjectiveModel {m : ℕ} (y : Fin (m + 1) → K) : Prop :=
  (∃ i, y i ≠ 0) ∧
    ∀ i, y i ≠ 0 → IntermediateField.adjoin k (Set.range fun j => y j / y i) = ⊤

def affinePiece {m : ℕ} (y : Fin (m + 1) → K) (i : Fin (m + 1)) : Subalgebra k K :=
  Algebra.adjoin k (Set.range fun j => y j / y i)

def localizationSet (A : Subalgebra k K) (P : Ideal A) : Set K :=
  {z | ∃ a b : A, b ∉ P ∧ z = (a : K) / (b : K)}

def IsLocalRingOfModel {m : ℕ} (y : Fin (m + 1) → K) (R : Subalgebra k K) : Prop :=
  ∃ i, y i ≠ 0 ∧ ∃ P : Ideal (affinePiece k y i), P.IsPrime ∧
    (R : Set K) = localizationSet k (affinePiece k y i) P

def IsNormalModel {m : ℕ} (y : Fin (m + 1) → K) : Prop :=
  ∀ R : Subalgebra k K, IsLocalRingOfModel k y R → IsIntegrallyClosed R

def IsSmoothModel {m : ℕ} (y : Fin (m + 1) → K) : Prop :=
  ∀ R : Subalgebra k K, IsLocalRingOfModel k y R → IsRegularLocalRing R

def ModelDominates {mW mX : ℕ} (yW : Fin (mW + 1) → K) (yX : Fin (mX + 1) → K) : Prop :=
  ∀ R : Subalgebra k K, IsLocalRingOfModel k yW R →
    ∃ R' : Subalgebra k K, IsLocalRingOfModel k yX R' ∧ RingDominates (R' : Set K) (R : Set K)

def IsPrimeDivisorOf {m : ℕ} (y : Fin (m + 1) → K) (E : Subalgebra k K) : Prop :=
  IsLocalRingOfModel k y E ∧ ringKrullDim E = 1

def IsDivisorial (μ : AddValuation K (WithTop ℤ)) : Prop :=
  (∀ c : k, c ≠ 0 → μ (algebraMap k K c) = 0) ∧
    (∀ n : ℤ, ∃ f : K, μ f = (n : WithTop ℤ)) ∧
    ∃ A : Subalgebra k K, A.FG ∧ IsIntegrallyClosed A ∧
      (∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) ∧
      ∃ P : Ideal A, P.IsPrime ∧ P.height = 1 ∧ {f : K | 0 ≤ μ f} = localizationSet k A P

end Models

section Foliation

variable (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K]

def IsLocalGeneratorAt (D : Derivation k K K) (O : Subalgebra k K) (l : K) : Prop :=
  (∀ a ∈ O, l * D a ∈ O) ∧
    ∀ l' : K, (∀ a ∈ O, l' * D a ∈ O) → ∃ c ∈ O, l' = c * l

def maximalIdealOf (O : Subalgebra k K) : Ideal O :=
  Ideal.span {x : O | IsNonunitIn (O : Set K) (x : K)}

def IsLogCanonicalAt (O : Subalgebra k K) (θ : K → K) : Prop :=
  (∃ s ∈ O, ¬ IsNonunitIn (O : Set K) (θ s)) ∨
    ∀ n : ℕ, ∃ z ∈ O, IsNonunitIn (O : Set K) z ∧
      θ^[n] z ∉ ((↑) : O → K) '' ((maximalIdealOf k O ^ 2 : Ideal O) : Set O)

def InLogCanonicalLocus (D : Derivation k K K) (O : Subalgebra k K) : Prop :=
  ∃ l : K, IsLocalGeneratorAt k D O l ∧ IsLogCanonicalAt k O (fun a => l * D a)

def InNonLogCanonicalLocus (D : Derivation k K K) {mX : ℕ} (yX : Fin (mX + 1) → K)
    (O : Subalgebra k K) : Prop :=
  IsLocalRingOfModel k yX O ∧ ¬ InLogCanonicalLocus k D O

def IsIsoOverLogCanonicalLocus (D : Derivation k K K) {mW mX : ℕ} (yW : Fin (mW + 1) → K)
    (yX : Fin (mX + 1) → K) : Prop :=
  (∀ O : Subalgebra k K, IsLocalRingOfModel k yX O → InLogCanonicalLocus k D O →
      IsLocalRingOfModel k yW O) ∧
    ∀ O' O : Subalgebra k K, IsLocalRingOfModel k yW O' → IsLocalRingOfModel k yX O →
      InLogCanonicalLocus k D O → RingDominates (O : Set K) (O' : Set K) → O' = O

def IsLocalEquationOfDelta (D : Derivation k K K) {mW mX : ℕ} (yW : Fin (mW + 1) → K)
    (yX : Fin (mX + 1) → K) (m : ℕ) (O : Subalgebra k K) (g : K) : Prop :=
  g ≠ 0 ∧
    ∀ E : Subalgebra k K, IsPrimeDivisorOf k yW E → (O : Set K) ⊆ E →
      ∀ ν : AddValuation K (WithTop ℤ), IsNormalizedValuationOf ν (E : Set K) →
        ∀ OX : Subalgebra k K, IsLocalRingOfModel k yX OX → ValuationDominates ν (OX : Set K) →
          (InLogCanonicalLocus k D OX → ν g = 0) ∧
          (¬ InLogCanonicalLocus k D OX → ∀ l : K, IsLocalGeneratorAt k D OX l →
            OrderOfDerivationEq ν (fun a => l * D a) m (ν g))

def IsQCartierDelta (D : Derivation k K K) {mW mX : ℕ} (yW : Fin (mW + 1) → K)
    (yX : Fin (mX + 1) → K) (m : ℕ) : Prop :=
  0 < m ∧ ∀ O : Subalgebra k K, IsLocalRingOfModel k yW O →
    ∃ g : K, IsLocalEquationOfDelta k D yW yX m O g

def IsValuativelyLogCanonical (D : Derivation k K K) {mW mX : ℕ} (yW : Fin (mW + 1) → K)
    (yX : Fin (mX + 1) → K) (m : ℕ) : Prop :=
  ∀ μ : AddValuation K (WithTop ℤ), IsDivisorial k μ →
    ∀ OX : Subalgebra k K, IsLocalRingOfModel k yX OX → ValuationDominates μ (OX : Set K) →
      ¬ InLogCanonicalLocus k D OX →
      ∀ l : K, IsLocalGeneratorAt k D OX l →
        ∀ O : Subalgebra k K, IsLocalRingOfModel k yW O → ValuationDominates μ (O : Set K) →
          ∀ g : K, IsLocalEquationOfDelta k D yW yX m O g →
            OrderOfDerivationLE μ (fun a => l * D a) m (μ g)

def _root_.Foliation.Statement.IsValuativelyLogCanonicalModel (D : Derivation k K K) {mW mX : ℕ} (yW : Fin (mW + 1) → K)
    (yX : Fin (mX + 1) → K) : Prop :=
  IsProjectiveModel k yW ∧ IsNormalModel k yW ∧ ModelDominates k yW yX ∧
    IsIsoOverLogCanonicalLocus k D yW yX ∧
    ∃ m : ℕ, IsQCartierDelta k D yW yX m ∧ IsValuativelyLogCanonical k D yW yX m

def nonLogCanonicalLocusIdeal (D : Derivation k K K) {mX : ℕ} (yX : Fin (mX + 1) → K) (OX : Subalgebra k K) :
    Set OX :=
  {x : OX | ∀ P : Ideal OX, P.IsPrime → ∀ R : Subalgebra k K, (R : Set K) = localizationSet k OX P →
    InNonLogCanonicalLocus k D yX R → x ∈ P}

def NonLogCanonicalLocusIdealInvertible (D : Derivation k K K) {mW mX : ℕ} (yW : Fin (mW + 1) → K)
    (yX : Fin (mX + 1) → K) : Prop :=
  ∀ O : Subalgebra k K, IsLocalRingOfModel k yW O →
    ∀ OX : Subalgebra k K, IsLocalRingOfModel k yX OX → RingDominates (OX : Set K) (O : Set K) →
      (Ideal.span {y : O | ∃ x ∈ nonLogCanonicalLocusIdeal k D yX OX, (x : K) = (y : K)}).IsPrincipal

end Foliation

def _root_.Foliation.Statement.ExistsValuativelyLogCanonicalModel : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K]
    (D : Derivation k K K), D ≠ 0 →
    ∀ (mX : ℕ) (yX : Fin (mX + 1) → K), IsProjectiveModel k yX → IsSmoothModel k yX →
    ∃ (mW : ℕ) (yW : Fin (mW + 1) → K), IsValuativelyLogCanonicalModel k D yW yX

def _root_.Foliation.Statement.ExistsValuativelyLogCanonicalModelPrincipalizing : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K]
    (D : Derivation k K K), D ≠ 0 →
    ∀ (mX : ℕ) (yX : Fin (mX + 1) → K), IsProjectiveModel k yX → IsSmoothModel k yX →
    ∃ (mW : ℕ) (yW : Fin (mW + 1) → K), IsValuativelyLogCanonicalModel k D yW yX ∧ NonLogCanonicalLocusIdealInvertible k D yW yX

theorem existsValuativelyLogCanonicalModel_of_principalizing (h : ExistsValuativelyLogCanonicalModelPrincipalizing.{u}) : ExistsValuativelyLogCanonicalModel.{u} := by
  intro k K _ _ _ _ D hD mX yX hX hs
  obtain ⟨mW, yW, hc, -⟩ := h k K D hD mX yX hX hs
  exact ⟨mW, yW, hc⟩

end Foliation.Statement.ProjectiveCoordinates
