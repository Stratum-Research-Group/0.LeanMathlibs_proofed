import Foliation.Curves.LocalToGlobal.NormalizationState
import Foliation.Curves.LocalToGlobal.NormalisedDataStatement
import Foliation.Curves.GlobalStep.VeryGoodAtOneMaximalIdealStatement

universe u

namespace Foliation.Curves.LocalToGlobal

open Desingularization.LogRegularModels Compat.Torification Statement.CompleteModels GlobalStep

def KummerVeryGoodDataUnderUnitMultiples : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K)
    (y : Subalgebra k K) (l fπ : K), IsLocalRing y → IsNoetherianRing y → IsIntegrallyClosed y →
    (∀ x : K, ∃ a ∈ y, ∃ b ∈ y, b ≠ 0 ∧ x = a / b) →
    ∀ (r m : ℕ) (G : Fin r → K), 0 < r → 0 < m → (∀ i, G i ∈ y) →
    ∀ (a : Fin r → ℕ) (c0 : Fin r → ℤ), (∀ i, 0 < a i) →
    ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (n : Fin r → L) (ζ : L),
      (∀ i, n i ^ m = algebraMap K L (G i)) → IsPrimitiveRoot ζ m →
      IntermediateField.adjoin K (insert ζ (Set.range n)) = ⊤ →
    ∀ (Ot : Subalgebra k L),
      (Ot : Set L) = {x | ∃ p : Polynomial K, p.Monic ∧ (∀ j, p.coeff j ∈ y) ∧ p.eval₂ (algebraMap K L) x = 0} →
      (∀ M : Ideal Ot, M.IsMaximal → KummerVeryGoodDataAt D l fπ n a c0 Ot M) →
    ∀ υ : Fin r → K, (∀ i, υ i ∈ y ∧ υ i ≠ 0 ∧ (υ i)⁻¹ ∈ y) →
    ∀ (L' : Type u) [Field L'] [Algebra K L'] [Algebra k L'] [IsScalarTower k K L'] (n' : Fin r → L') (ζ' : L'),
      (∀ i, n' i ^ m = algebraMap K L' (υ i * G i)) → IsPrimitiveRoot ζ' m →
      IntermediateField.adjoin K (insert ζ' (Set.range n')) = ⊤ →
    ∀ (Ot' : Subalgebra k L'),
      (Ot' : Set L') = {x | ∃ p : Polynomial K, p.Monic ∧ (∀ j, p.coeff j ∈ y) ∧ p.eval₂ (algebraMap K L') x = 0} →
    ∀ M' : Ideal Ot', M'.IsMaximal → KummerVeryGoodDataAt D l fπ n' a c0 Ot' M'

def ModelPointEqOnLcLocus : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K), D ≠ 0 →
    ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k K), IsCompleteModel k AX → IsSmoothModel k AX →
    ∀ W : Model k K, IsPrincipalizingBlowupModel D (spaceOfAffineCharts AX) W →
    ∀ y ∈ W, ∀ R₀ ∈ spaceOfAffineCharts AX, Dominates y R₀ → InLogCanonicalLocus k D R₀ → y = R₀

end Foliation.Curves.LocalToGlobal
