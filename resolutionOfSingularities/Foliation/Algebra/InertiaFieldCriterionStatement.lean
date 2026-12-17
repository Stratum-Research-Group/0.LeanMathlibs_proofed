import Foliation.Algebra.EssentiallyEtaleDefs

universe u

namespace Foliation.Algebra

def UnramifiedIffLeInertiaField : Prop :=
  ∀ (P F N : Type u) [CommRing P] [IsDomain P] [IsIntegrallyClosed P] [IsNoetherianRing P] [Field F] [Field N]
    [Algebra P F] [IsFractionRing P F] [Algebra F N] [Algebra P N] [IsScalarTower P F N]
    [FiniteDimensional F N] [IsGalois F N] (NN : Ideal (integralClosure P N)) [NN.IsPrime]
    (I : Subgroup (N ≃ₐ[F] N)),
    (∀ σ : N ≃ₐ[F] N, σ ∈ I ↔
      ∀ x y : integralClosure P N, (y : N) = σ (x : N) → y - x ∈ NN) →
    ∀ F' : IntermediateField F N,
      (F' ≤ IntermediateField.fixedField I ↔
        Algebra.FormallyUnramified P (Localization.AtPrime (NN.comap
          (Subalgebra.inclusion (inf_le_left : integralClosureIn P F' ≤ integralClosure P N)))))

def UnramifiedDescendsIntegralClosure : Prop :=
  ∀ (P K L : Type u) [CommRing P] [IsDomain P] [IsIntegrallyClosed P] [IsNoetherianRing P] [Field K] [Field L]
    [Algebra P K] [IsFractionRing P K] [CharZero K] [Algebra K L] [Algebra P L]
    [IsScalarTower P K L] (F₁ F₂ : IntermediateField K L) [FiniteDimensional K F₂]
    (h : F₁ ≤ F₂) (q₂ : Ideal (integralClosureIn P F₂)) [q₂.IsPrime]
    (q₁ : Ideal (integralClosureIn P F₁)) [q₁.IsPrime],
    (∀ x : integralClosureIn P F₁, x ∈ q₁ ↔ Subalgebra.inclusion (integralClosureIn_mono h) x ∈ q₂) →
    Algebra.FormallyUnramified P (Localization.AtPrime q₂) →
      Algebra.FormallyUnramified P (Localization.AtPrime q₁)

end Foliation.Algebra
