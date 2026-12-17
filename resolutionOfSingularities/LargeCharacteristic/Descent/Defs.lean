import LargeCharacteristic.LocalInvariant.Defs
import LargeCharacteristic.Stage.Invariant

noncomputable section

namespace LargeCharacteristic

namespace Descent

open IsLocalRing

universe u

section

variable {N : ℕ} (g : Gauge N) (O : Type*) [CommRing O] [IsLocalRing O] [IsNoetherianRing O]

abbrev Completion : Type _ := AdicCompletion (maximalIdeal O) O

def mu : ℕ := ClassDD.mu (Completion O)

def inv : ENNReal := ClassDD.inv (Completion O) g

def io : Lex (ℕᵒᵈ × ENNReal) := ioValue (mu O) (inv g O)

def ideal (a : ℝ) : Ideal O :=
  (ClassDD.dIdeal (Completion O) g a).comap (algebraMap O (Completion O))

def centre : Ideal O :=
  (ClassDD.pStar (Completion O) g).comap (algebraMap O (Completion O))

structure DescentAt : Prop where
  centre_isPrime : (centre g O).IsPrime
  map_centre : (centre g O).map (algebraMap O (Completion O)) = ClassDD.pStar (Completion O) g
  map_ideal : ∀ a : ℝ, 0 < a → a ≤ 1 →
    (ideal g O a).map (algebraMap O (Completion O)) = ClassDD.dIdeal (Completion O) g a
  ideal_isPrimary : ∀ a : ℝ, 0 < a → a ≤ 1 → (ideal g O a).IsPrimary
  radical_ideal : ∀ a : ℝ, 0 < a → a ≤ 1 → (ideal g O a).radical = centre g O
  io_le : ∀ (y : Ideal O) [y.IsPrime], io g O ≤ io g (Localization.AtPrime y)
  io_eq_iff : ∀ (y : Ideal O) [y.IsPrime],
    io g (Localization.AtPrime y) = io g O ↔ centre g O ≤ y
  centre_localization : ∀ (y : Ideal O) [y.IsPrime], centre g O ≤ y →
    centre g (Localization.AtPrime y) = (centre g O).map (algebraMap O (Localization.AtPrime y))
  ideal_localization : ∀ (y : Ideal O) [y.IsPrime], centre g O ≤ y → ∀ a : ℝ, 0 < a → a ≤ 1 →
    ideal g (Localization.AtPrime y) a = (ideal g O a).map (algebraMap O (Localization.AtPrime y))

end

def DescentUpTo (k : Type u) [Field k] (d : ℕ) {N : ℕ} (g : Gauge N) (n : ℕ) : Prop :=
  ∀ (O : Type u) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [Algebra k O],
    EFTLocal k d O → ringKrullDim O ≤ (n : WithBot ℕ∞) → DescentAt g O

end Descent

end LargeCharacteristic

end
