import LargeCharacteristic.Stage.Basic

noncomputable section

universe u

open scoped ENNReal

namespace LargeCharacteristic

structure EFTLocal (k : Type u) [Field k] (d : ℕ) (O : Type u) [CommRing O] [Algebra k O] :
    Prop where
  isLocalRing : IsLocalRing O
  isDomain : IsDomain O
  essFiniteType : Algebra.EssFiniteType k O
  dim_le : ringKrullDim O ≤ ((d + 1 : ℕ) : WithBot ℕ∞)
  infinite_field : ∃ s : O, ∀ g : Polynomial k, g ≠ 0 → IsUnit (Polynomial.aeval s g)

def ioValue (μ : ℕ) (v : ℝ≥0∞) : Lex (ℕᵒᵈ × ℝ≥0∞) :=
  toLex (OrderDual.toDual μ, v)

def weightedMonomialIdeal {O : Type*} [CommRing O] {e : ℕ} (Y : Fin e → O) (w : Fin e → ℝ)
    (a : ℝ) : Ideal O :=
  Ideal.span {g | ∃ b : Fin e →₀ ℕ, a ≤ ∑ j, (b j : ℝ) * w j ∧ ∏ j, Y j ^ b j = g}

def IsInvariantLift {O : Type*} [CommRing O] [IsLocalRing O] (μ : ℕ) (ideal : ℝ → Ideal O)
    (centre : Ideal O) {m e f : ℕ} (x : Fin m → O) (Y : Fin e → O) (u : Fin f → O)
    (w : Fin e → ℚ) : Prop :=
  (∀ j, 0 < w j ∧ w j ≤ 1) ∧
    Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u) = IsLocalRing.maximalIdeal O ∧
    Module.finrank (IsLocalRing.ResidueField O) (IsLocalRing.CotangentSpace O) = m + e + f ∧
    ringKrullDim O = ((e + f : ℕ) : WithBot ℕ∞) ∧
    (∀ a : ℝ, 0 < a → a ≤ 1 →
      ideal a = Ideal.span (Set.range x) ⊔ weightedMonomialIdeal Y (fun j => (w j : ℝ)) a) ∧
    centre = Ideal.span (Set.range x ∪ Set.range Y) ∧
    ∀ i, ∃ c : ℕ → O, (∀ l, 1 ≤ l → l ≤ μ → c l ∈ weightedMonomialIdeal Y (fun j => (w j : ℝ)) l) ∧
      x i ^ μ + ∑ l ∈ Finset.Icc 1 μ, c l * x i ^ (μ - l) = 0

def vertexAlgebra {O : Type*} [CommRing O] {m e : ℕ} (x : Fin m → O) (Y : Fin e → O) (N : ℕ)
    (n : Fin e → ℕ) : Subalgebra O (Laurent O 1) :=
  Algebra.adjoin O ({Laurent.tau 0} ∪ Set.range (fun i => Laurent.monomial (fun _ => -(N : ℤ)) (x i)) ∪
    Set.range (fun j => Laurent.monomial (fun _ => -(n j : ℤ)) (Y j)))

def vertexT {O : Type*} [CommRing O] {m e : ℕ} (x : Fin m → O) (Y : Fin e → O) (N : ℕ)
    (n : Fin e → ℕ) : vertexAlgebra x Y N n :=
  ⟨Laurent.tau 0, Algebra.subset_adjoin (Or.inl (Or.inl rfl))⟩

def vertexX {O : Type*} [CommRing O] {m e : ℕ} (x : Fin m → O) (Y : Fin e → O) (N : ℕ)
    (n : Fin e → ℕ) (i : Fin m) : vertexAlgebra x Y N n :=
  ⟨Laurent.monomial (fun _ => -(N : ℤ)) (x i), Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))⟩

def vertexY {O : Type*} [CommRing O] {m e : ℕ} (x : Fin m → O) (Y : Fin e → O) (N : ℕ)
    (n : Fin e → ℕ) (j : Fin e) : vertexAlgebra x Y N n :=
  ⟨Laurent.monomial (fun _ => -(n j : ℤ)) (Y j), Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)⟩

structure StageInvariant (k : Type u) [Field k] (d : ℕ) where

  mu : (O : Type u) → [CommRing O] → [Algebra k O] → ℕ

  inv : (O : Type u) → [CommRing O] → [Algebra k O] → ℝ≥0∞

  ideal : (O : Type u) → [CommRing O] → [Algebra k O] → ℝ → Ideal O

  centre : (O : Type u) → [CommRing O] → [Algebra k O] → Ideal O

  den : ℝ≥0∞ → ℕ

  one_le_mu : ∀ (O : Type u) [CommRing O] [Algebra k O], EFTLocal k d O → 1 ≤ mu O

  den_pos : ∀ v, 0 < den v

  centre_isPrime : ∀ (O : Type u) [CommRing O] [Algebra k O], EFTLocal k d O → (centre O).IsPrime

  ideal_primary : ∀ (O : Type u) [CommRing O] [Algebra k O], EFTLocal k d O → ∀ a : ℝ, 0 < a → a ≤ 1 →
    ∀ s g : O, s ∉ centre O → s * g ∈ ideal O a → g ∈ ideal O a

  map_algEquiv : ∀ (O O' : Type u) [CommRing O] [CommRing O'] [Algebra k O] [Algebra k O']
    (φ : O ≃ₐ[k] O'), EFTLocal k d O →
      mu O' = mu O ∧ inv O' = inv O ∧
        (∀ a : ℝ, 0 < a → a ≤ 1 → ideal O' a = (ideal O a).map φ) ∧ centre O' = (centre O).map φ

  delta : ∀ (O : Type u) [CommRing O] [Algebra k O], EFTLocal k d O → ∀ (y : Ideal O) [y.IsPrime],
    ioValue (mu O) (inv O) ≤ ioValue (mu (Localization.AtPrime y)) (inv (Localization.AtPrime y)) ∧
      (ioValue (mu (Localization.AtPrime y)) (inv (Localization.AtPrime y)) =
        ioValue (mu O) (inv O) ↔ centre O ≤ y) ∧
      (centre O ≤ y → ∀ a : ℝ, 0 < a → a ≤ 1 →
        ideal (Localization.AtPrime y) a = (ideal O a).map (algebraMap O (Localization.AtPrime y)))

  reg : ∀ (O : Type u) [CommRing O] [Algebra k O], EFTLocal k d O →
    (mu O = 1 ↔ IsRegularLocalRing O)

  sep : ∀ (O : Type u) [CommRing O] [Algebra k O] [IsLocalRing O], EFTLocal k d O →
    ∀ (P : Ideal (Polynomial O)) [P.IsPrime], P = (IsLocalRing.maximalIdeal O).map Polynomial.C →
      ioValue (mu (Localization.AtPrime P)) (inv (Localization.AtPrime P)) =
          ioValue (mu O) (inv O) ∧
        ∀ a : ℝ, 0 < a → a ≤ 1 →
          ideal (Localization.AtPrime P) a = (ideal O a).map (algebraMap O (Localization.AtPrime P))

  lift : ∀ (O : Type u) [CommRing O] [Algebra k O] [IsLocalRing O], EFTLocal k d O →
    ∃ (m e f : ℕ) (x : Fin m → O) (Y : Fin e → O) (u : Fin f → O) (w : Fin e → ℚ),
      IsInvariantLift (mu O) (ideal O) (centre O) x Y u w

  den_spec : ∀ (O : Type u) [CommRing O] [Algebra k O] [IsLocalRing O], EFTLocal k d O →
    ∀ (m e f : ℕ) (x : Fin m → O) (Y : Fin e → O) (u : Fin f → O) (w : Fin e → ℚ),
      IsInvariantLift (mu O) (ideal O) (centre O) x Y u w →
        ∀ j, ∃ z : ℤ, (den (inv O) : ℚ) * w j = z

  gen : ∀ (B : Type u) [CommRing B] [Algebra k B], Algebra.FiniteType k B →
    ∀ (q : Ideal B) [q.IsPrime], EFTLocal k d (Localization.AtPrime q) →
      ∃ g : B, g ∉ q ∧ ∀ (z : Ideal B) [z.IsPrime], q ≤ z → g ∉ z →
        EFTLocal k d (Localization.AtPrime z) →
          ioValue (mu (Localization.AtPrime z)) (inv (Localization.AtPrime z)) =
            ioValue (mu (Localization.AtPrime q)) (inv (Localization.AtPrime q))

  vertex : ∀ (O : Type u) [CommRing O] [Algebra k O] [IsLocalRing O], EFTLocal k d O →
    ringKrullDim O ≤ (d : WithBot ℕ∞) → 1 < mu O →
    ∀ (m e f : ℕ) (x : Fin m → O) (Y : Fin e → O) (u : Fin f → O) (N : ℕ) (n : Fin e → ℕ),
      0 < N → IsInvariantLift (mu O) (ideal O) (centre O) x Y u (fun j => (n j : ℚ) / N) →
      ∀ (q₁ : Ideal (vertexAlgebra x Y N n)) [q₁.IsPrime], IsHomogeneousIdealOf q₁ →
        vertexT x Y N n ∈ q₁ →
        (IsLocalRing.maximalIdeal O).map (algebraMap O (vertexAlgebra x Y N n)) ≤ q₁ →
        ¬ ((∀ i, vertexX x Y N n i ∈ q₁) ∧ ∀ j, vertexY x Y N n j ∈ q₁) →
          ioValue (mu O) (inv O) <
            ioValue (mu (Localization.AtPrime q₁)) (inv (Localization.AtPrime q₁))

  acc : ∀ (μ₀ : ℕ) (s : ℕ → ℝ≥0∞),
    (∀ n, ∃ (O : Type u) (_ : CommRing O) (_ : Algebra k O), EFTLocal k d O ∧ mu O ≤ μ₀ ∧
      inv O = s n) →
    Monotone s → ∃ N, ∀ n, N ≤ n → s n = s N

namespace StageInvariant

variable {k : Type u} [Field k] {d : ℕ} (I : StageInvariant k d)

def io (O : Type u) [CommRing O] [Algebra k O] : Lex (ℕᵒᵈ × ℝ≥0∞) :=
  ioValue (I.mu O) (I.inv O)

end StageInvariant

end LargeCharacteristic

end
