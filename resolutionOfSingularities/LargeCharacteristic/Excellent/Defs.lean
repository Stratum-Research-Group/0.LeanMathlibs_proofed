import LargeCharacteristic.StatementExcellent
import LargeCharacteristic.Stage.Invariant

noncomputable section

universe u

open scoped ENNReal

namespace LargeCharacteristic

namespace Excellent

structure ExcLocal (k : Type u) [Field k] (d : ℕ) (O : Type u) [CommRing O] [Algebra k O] :
    Prop where
  isLocalRing : IsLocalRing O
  isDomain : IsDomain O
  excellent : IsExcellentRing O
  dim_le : ringKrullDim O ≤ ((d + 1 : ℕ) : WithBot ℕ∞)
  infinite_field : ∃ s : O, ∀ g : Polynomial k, g ≠ 0 → IsUnit (Polynomial.aeval s g)

structure ExcStageInvariant (k : Type u) [Field k] (d : ℕ) where

  mu : (O : Type u) → [CommRing O] → [Algebra k O] → ℕ

  inv : (O : Type u) → [CommRing O] → [Algebra k O] → ℝ≥0∞

  ideal : (O : Type u) → [CommRing O] → [Algebra k O] → ℝ → Ideal O

  centre : (O : Type u) → [CommRing O] → [Algebra k O] → Ideal O

  den : ℝ≥0∞ → ℕ

  one_le_mu : ∀ (O : Type u) [CommRing O] [Algebra k O], ExcLocal k d O → 1 ≤ mu O

  den_pos : ∀ v, 0 < den v

  centre_isPrime : ∀ (O : Type u) [CommRing O] [Algebra k O], ExcLocal k d O →
    (centre O).IsPrime

  ideal_primary : ∀ (O : Type u) [CommRing O] [Algebra k O], ExcLocal k d O →
    ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ s g : O, s ∉ centre O → s * g ∈ ideal O a → g ∈ ideal O a

  map_algEquiv : ∀ (O O' : Type u) [CommRing O] [CommRing O'] [Algebra k O] [Algebra k O']
    (φ : O ≃ₐ[k] O'), ExcLocal k d O →
      mu O' = mu O ∧ inv O' = inv O ∧
        (∀ a : ℝ, 0 < a → a ≤ 1 → ideal O' a = (ideal O a).map φ) ∧ centre O' = (centre O).map φ

  delta : ∀ (O : Type u) [CommRing O] [Algebra k O], ExcLocal k d O →
    ∀ (y : Ideal O) [y.IsPrime],
    ioValue (mu O) (inv O) ≤ ioValue (mu (Localization.AtPrime y)) (inv (Localization.AtPrime y)) ∧
      (ioValue (mu (Localization.AtPrime y)) (inv (Localization.AtPrime y)) =
        ioValue (mu O) (inv O) ↔ centre O ≤ y) ∧
      (centre O ≤ y → ∀ a : ℝ, 0 < a → a ≤ 1 →
        ideal (Localization.AtPrime y) a = (ideal O a).map (algebraMap O (Localization.AtPrime y)))

  reg : ∀ (O : Type u) [CommRing O] [Algebra k O], ExcLocal k d O →
    (mu O = 1 ↔ IsRegularLocalRing O)

  sep : ∀ (O : Type u) [CommRing O] [Algebra k O] [IsLocalRing O], ExcLocal k d O →
    ∀ (P : Ideal (Polynomial O)) [P.IsPrime], P = (IsLocalRing.maximalIdeal O).map Polynomial.C →
      ioValue (mu (Localization.AtPrime P)) (inv (Localization.AtPrime P)) =
          ioValue (mu O) (inv O) ∧
        ∀ a : ℝ, 0 < a → a ≤ 1 →
          ideal (Localization.AtPrime P) a = (ideal O a).map (algebraMap O (Localization.AtPrime P))

  lift : ∀ (O : Type u) [CommRing O] [Algebra k O] [IsLocalRing O], ExcLocal k d O →
    ∃ (m e f : ℕ) (x : Fin m → O) (Y : Fin e → O) (u : Fin f → O) (w : Fin e → ℚ),
      IsInvariantLift (mu O) (ideal O) (centre O) x Y u w

  den_spec : ∀ (O : Type u) [CommRing O] [Algebra k O] [IsLocalRing O], ExcLocal k d O →
    ∀ (m e f : ℕ) (x : Fin m → O) (Y : Fin e → O) (u : Fin f → O) (w : Fin e → ℚ),
      IsInvariantLift (mu O) (ideal O) (centre O) x Y u w →
        ∀ j, ∃ z : ℤ, (den (inv O) : ℚ) * w j = z

  gen : ∀ (B : Type u) [CommRing B] [Algebra k B], IsExcellentRing B →
    ∀ (q : Ideal B) [q.IsPrime], ExcLocal k d (Localization.AtPrime q) →
      ∃ g : B, g ∉ q ∧ ∀ (z : Ideal B) [z.IsPrime], q ≤ z → g ∉ z →
        ExcLocal k d (Localization.AtPrime z) →
          ioValue (mu (Localization.AtPrime z)) (inv (Localization.AtPrime z)) =
            ioValue (mu (Localization.AtPrime q)) (inv (Localization.AtPrime q))

  vertex : ∀ (O : Type u) [CommRing O] [Algebra k O] [IsLocalRing O], ExcLocal k d O →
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
    (∀ n, ∃ (O : Type u) (_ : CommRing O) (_ : Algebra k O), ExcLocal k d O ∧ mu O ≤ μ₀ ∧
      inv O = s n) →
    Monotone s → ∃ N, ∀ n, N ≤ n → s n = s N

namespace ExcStageInvariant

variable {k : Type u} [Field k] {d : ℕ} (I : ExcStageInvariant k d)

def io (O : Type u) [CommRing O] [Algebra k O] : Lex (ℕᵒᵈ × ℝ≥0∞) :=
  ioValue (I.mu O) (I.inv O)

end ExcStageInvariant

def ExcellentFiniteTypeStable (k : Type u) [Field k] : Prop :=
  ∀ (R S : Type u) [CommRing R] [CommRing S] [Algebra k R] [Algebra R S] [Algebra.FiniteType R S],
    IsExcellentRing R → IsExcellentRing S

end Excellent

end LargeCharacteristic

end
