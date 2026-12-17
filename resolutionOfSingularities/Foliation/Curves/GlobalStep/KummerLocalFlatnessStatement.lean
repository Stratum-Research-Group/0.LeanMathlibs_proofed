import Foliation.Curves.GlobalStep.KummerGaloisTransitive
import Foliation.Curves.GlobalStep.VeryGoodPointStatements

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification IsLocalRing

universe u

def KummerNormalizationLocallyFlatUnramified : Prop :=
  ∀ (k K L : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] [FiniteDimensional K L] [IsGalois K L] (y : Subalgebra k K),
    IsLocalRing y → IsNoetherianRing y → IsIntegrallyClosed y → IsFractionRing y K →
    ∀ (F : IntermediateField K L) (m s : ℕ) (G : Fin s → K) (u : Fin s → L), 0 < m →
      (∀ j, G j ∈ y ∧ G j ≠ 0 ∧ (G j)⁻¹ ∈ y) → (∀ j, u j ^ m = algebraMap K L (G j)) →
      F ⊔ IntermediateField.adjoin K (Set.range u) = ⊤ →
    ∀ (Ot : Subalgebra k L) (OF : Subalgebra k F),
      (Ot : Set L) = integralClosureSet (L := L) y → (OF : Set F) = integralClosureSet (L := F) y →
    ∀ (M : Ideal Ot) (MF : Ideal OF), M.IsMaximal →
      (∀ (x : F) (hx : x ∈ OF) (hx' : (x : L) ∈ Ot), ((⟨x, hx⟩ : OF) ∈ MF ↔ (⟨(x : L), hx'⟩ : Ot) ∈ M)) →
    ∀ [IsLocalRing (localizationAt OF MF)] [IsLocalRing (localizationAt Ot M)],
      ∃ φ : localizationAt OF MF →+* localizationAt Ot M, (∀ z, (φ z : L) = ((z : F) : L)) ∧ IsLocalHom φ ∧
        (letI := φ.toAlgebra; Module.Flat (localizationAt OF MF) (localizationAt Ot M)) ∧
        (maximalIdeal (localizationAt OF MF)).map φ = maximalIdeal (localizationAt Ot M) ∧
        (letI := φ.toAlgebra; ∀ _ : IsLocalHom (algebraMap (localizationAt OF MF) (localizationAt Ot M)),
          Algebra.IsAlgebraic (ResidueField (localizationAt OF MF)) (ResidueField (localizationAt Ot M)))

end Foliation.Curves.GlobalStep
