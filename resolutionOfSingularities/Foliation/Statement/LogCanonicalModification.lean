import Mathlib

namespace Foliation.Statement.CompleteModels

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

def localizationSet (A : Subalgebra k K) (P : Ideal A) : Set K :=
  {z | ∃ a b : A, b ∉ P ∧ z = (a : K) / (b : K)}

def IsLocalRingOfModel {s : ℕ} (A : Fin s → Subalgebra k K) (R : Subalgebra k K) : Prop :=
  ∃ j, ∃ P : Ideal (A j), P.IsPrime ∧ (R : Set K) = localizationSet k (A j) P

def IsValuationRingOver (V : ValuationSubring K) : Prop :=
  ∀ c : k, algebraMap k K c ∈ V

def IsModelData {s : ℕ} (A : Fin s → Subalgebra k K) : Prop :=
  0 < s ∧ ∀ j, (A j).FG ∧ ∀ x : K, ∃ a ∈ A j, ∃ b ∈ A j, b ≠ 0 ∧ x = a / b

def IsSeparatedModel {s : ℕ} (A : Fin s → Subalgebra k K) : Prop :=
  ∀ V : ValuationSubring K, IsValuationRingOver k V →
    ∀ R₁ R₂ : Subalgebra k K, IsLocalRingOfModel k A R₁ → IsLocalRingOfModel k A R₂ →
      RingDominates (R₁ : Set K) (V : Set K) → RingDominates (R₂ : Set K) (V : Set K) → R₁ = R₂

def IsValuativelyComplete {s : ℕ} (A : Fin s → Subalgebra k K) : Prop :=
  ∀ V : ValuationSubring K, IsValuationRingOver k V →
    ∃ R : Subalgebra k K, IsLocalRingOfModel k A R ∧ RingDominates (R : Set K) (V : Set K)

def IsCompleteModel {s : ℕ} (A : Fin s → Subalgebra k K) : Prop :=
  IsModelData k A ∧ IsSeparatedModel k A ∧ IsValuativelyComplete k A

def IsNormalModel {s : ℕ} (A : Fin s → Subalgebra k K) : Prop :=
  ∀ R : Subalgebra k K, IsLocalRingOfModel k A R → IsIntegrallyClosed R

def IsSmoothModel {s : ℕ} (A : Fin s → Subalgebra k K) : Prop :=
  ∀ R : Subalgebra k K, IsLocalRingOfModel k A R → IsRegularLocalRing R

def ModelDominates {sW sX : ℕ} (AW : Fin sW → Subalgebra k K) (AX : Fin sX → Subalgebra k K) :
    Prop :=
  ∀ R : Subalgebra k K, IsLocalRingOfModel k AW R →
    ∃ R' : Subalgebra k K, IsLocalRingOfModel k AX R' ∧ RingDominates (R' : Set K) (R : Set K)

def IsPrimeDivisorOf {s : ℕ} (A : Fin s → Subalgebra k K) (E : Subalgebra k K) : Prop :=
  IsLocalRingOfModel k A E ∧ ringKrullDim E = 1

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

def InNonLogCanonicalLocus (D : Derivation k K K) {sX : ℕ} (AX : Fin sX → Subalgebra k K)
    (O : Subalgebra k K) : Prop :=
  IsLocalRingOfModel k AX O ∧ ¬ InLogCanonicalLocus k D O

def IsIsoOverLogCanonicalLocus (D : Derivation k K K) {sW sX : ℕ} (AW : Fin sW → Subalgebra k K)
    (AX : Fin sX → Subalgebra k K) : Prop :=
  (∀ O : Subalgebra k K, IsLocalRingOfModel k AX O → InLogCanonicalLocus k D O →
      IsLocalRingOfModel k AW O) ∧
    ∀ O' O : Subalgebra k K, IsLocalRingOfModel k AW O' → IsLocalRingOfModel k AX O →
      InLogCanonicalLocus k D O → RingDominates (O : Set K) (O' : Set K) → O' = O

def IsLocalEquationOfDelta (D : Derivation k K K) {sW sX : ℕ} (AW : Fin sW → Subalgebra k K)
    (AX : Fin sX → Subalgebra k K) (m : ℕ) (O : Subalgebra k K) (g : K) : Prop :=
  g ≠ 0 ∧
    ∀ E : Subalgebra k K, IsPrimeDivisorOf k AW E → (O : Set K) ⊆ E →
      ∀ ν : AddValuation K (WithTop ℤ), IsNormalizedValuationOf ν (E : Set K) →
        ∀ OX : Subalgebra k K, IsLocalRingOfModel k AX OX → ValuationDominates ν (OX : Set K) →
          (InLogCanonicalLocus k D OX → ν g = 0) ∧
          (¬ InLogCanonicalLocus k D OX → ∀ l : K, IsLocalGeneratorAt k D OX l →
            OrderOfDerivationEq ν (fun a => l * D a) m (ν g))

def IsQCartierDelta (D : Derivation k K K) {sW sX : ℕ} (AW : Fin sW → Subalgebra k K)
    (AX : Fin sX → Subalgebra k K) (m : ℕ) : Prop :=
  0 < m ∧ ∀ O : Subalgebra k K, IsLocalRingOfModel k AW O →
    ∃ g : K, IsLocalEquationOfDelta k D AW AX m O g

def IsValuativelyLogCanonical (D : Derivation k K K) {sW sX : ℕ} (AW : Fin sW → Subalgebra k K)
    (AX : Fin sX → Subalgebra k K) (m : ℕ) : Prop :=
  ∀ μ : AddValuation K (WithTop ℤ), IsDivisorial k μ →
    ∀ OX : Subalgebra k K, IsLocalRingOfModel k AX OX → ValuationDominates μ (OX : Set K) →
      ¬ InLogCanonicalLocus k D OX →
      ∀ l : K, IsLocalGeneratorAt k D OX l →
        ∀ O : Subalgebra k K, IsLocalRingOfModel k AW O → ValuationDominates μ (O : Set K) →
          ∀ g : K, IsLocalEquationOfDelta k D AW AX m O g →
            OrderOfDerivationLE μ (fun a => l * D a) m (μ g)

def IsLogCanonicalModification (D : Derivation k K K) {sW sX : ℕ} (AW : Fin sW → Subalgebra k K)
    (AX : Fin sX → Subalgebra k K) : Prop :=
  IsCompleteModel k AW ∧ IsNormalModel k AW ∧ ModelDominates k AW AX ∧
    IsIsoOverLogCanonicalLocus k D AW AX ∧
    ∃ m : ℕ, IsQCartierDelta k D AW AX m ∧ IsValuativelyLogCanonical k D AW AX m

def nonLogCanonicalLocusIdeal (D : Derivation k K K) {sX : ℕ} (AX : Fin sX → Subalgebra k K) (OX : Subalgebra k K) :
    Set OX :=
  {x : OX | ∀ P : Ideal OX, P.IsPrime → ∀ R : Subalgebra k K, (R : Set K) = localizationSet k OX P →
    InNonLogCanonicalLocus k D AX R → x ∈ P}

def NonLogCanonicalLocusIdealInvertible (D : Derivation k K K) {sW sX : ℕ} (AW : Fin sW → Subalgebra k K)
    (AX : Fin sX → Subalgebra k K) : Prop :=
  ∀ O : Subalgebra k K, IsLocalRingOfModel k AW O →
    ∀ OX : Subalgebra k K, IsLocalRingOfModel k AX OX → RingDominates (OX : Set K) (O : Set K) →
      ∃ g : O, g ≠ 0 ∧
        Ideal.span {y : O | ∃ x ∈ nonLogCanonicalLocusIdeal k D AX OX, (x : K) = (y : K)} = Ideal.span {g}

end Foliation

def ExistsLogCanonicalModification : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K]
    (D : Derivation k K K), D ≠ 0 →
    ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k K), IsCompleteModel k AX → IsSmoothModel k AX →
    ∃ (sW : ℕ) (AW : Fin sW → Subalgebra k K), IsLogCanonicalModification k D AW AX

def ExistsLogCanonicalModificationPrincipalizing : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K]
    (D : Derivation k K K), D ≠ 0 →
    ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k K), IsCompleteModel k AX → IsSmoothModel k AX →
    ∃ (sW : ℕ) (AW : Fin sW → Subalgebra k K), IsLogCanonicalModification k D AW AX ∧ NonLogCanonicalLocusIdealInvertible k D AW AX

theorem existsLogCanonicalModification_of_principalizing (h : ExistsLogCanonicalModificationPrincipalizing.{u}) : ExistsLogCanonicalModification.{u} := by
  intro k K _ _ _ _ D hD sX AX hX hs
  obtain ⟨sW, AW, hc, -⟩ := h k K D hD sX AX hX hs
  exact ⟨sW, AW, hc⟩

theorem isCompleteModel_point (k : Type*) [Field k] :
    IsCompleteModel k (fun _ : Fin 1 => (⊥ : Subalgebra k k)) := by

  have hloc : ∀ P : Ideal (⊥ : Subalgebra k k), P.IsPrime →
      localizationSet k (⊥ : Subalgebra k k) P = Set.univ := by
    intro P hP
    ext z
    simp only [Set.mem_univ, iff_true]
    refine ⟨⟨z, Algebra.mem_bot.2 ⟨z, rfl⟩⟩, 1, ?_, by simp⟩
    exact (Ideal.ne_top_iff_one P).1 hP.ne_top
  have hR : ∀ R : Subalgebra k k,
      IsLocalRingOfModel k (fun _ : Fin 1 => (⊥ : Subalgebra k k)) R → (R : Set k) = Set.univ := by
    rintro R ⟨j, P, hP, hR⟩
    rw [hR]; exact hloc P hP
  have hbot : IsLocalRingOfModel k (fun _ : Fin 1 => (⊥ : Subalgebra k k)) ⊤ :=
    ⟨0, ⊥, Ideal.isPrime_bot, by rw [hloc ⊥ Ideal.isPrime_bot]; rfl⟩
  refine ⟨⟨Nat.one_pos, fun _ => ⟨Subalgebra.fg_bot, fun x => ?_⟩⟩, ?_, ?_⟩
  · exact ⟨x, Algebra.mem_bot.2 ⟨x, rfl⟩, 1, Subalgebra.one_mem _, one_ne_zero, by simp⟩
  · intro V _ R₁ R₂ h₁ h₂ _ _
    exact SetLike.coe_injective ((hR R₁ h₁).trans (hR R₂ h₂).symm)
  · intro V hV
    refine ⟨⊤, hbot, fun z _ => hV z, fun z _ => ?_⟩
    have hz : z⁻¹ ∈ V := hV z⁻¹
    simp only [IsNonunitIn, Algebra.coe_top, Set.mem_univ, not_true_eq_false, or_false]
    constructor
    · exact fun h => Or.inl h
    · rintro (h | h)
      · exact h
      · exact absurd hz h

end Foliation.Statement.CompleteModels
