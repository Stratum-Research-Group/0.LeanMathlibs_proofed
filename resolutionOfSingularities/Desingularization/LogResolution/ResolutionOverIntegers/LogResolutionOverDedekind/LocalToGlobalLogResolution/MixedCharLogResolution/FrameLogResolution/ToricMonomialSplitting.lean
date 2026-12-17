import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.RadicalRestrictDivisors
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension MvPolynomial

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitToricChart

section
variable (k : Type u) [CommRing k] {r₁ b : ℕ} {Q : AddSubmonoid (Fin (r₁ + b) → ℤ)} {Q₁ : AddSubmonoid (Fin r₁ → ℤ)}
  (hQ : IsProdNatOrthant Q Q₁) (c : ℕ)

variable {k c}

def truncate (q : Q) : Q₁ := ⟨fun i => q.1 (Fin.castAdd b i), ((hQ q.1).1 q.2).1⟩

theorem truncate_add (x y : Q) : truncate hQ (x + y) = truncate hQ x + truncate hQ y := by
  apply Subtype.ext
  funext i
  simp [truncate]

theorem natAdd_coord_nonneg (hQ : IsProdNatOrthant Q Q₁) (q : Q) (j : Fin b) : 0 ≤ q.1 (Fin.natAdd r₁ j) :=
  ((hQ q.1).1 q.2).2 j

end

section
variable {k : Type u} [CommRing k] {r₁ b : ℕ} {Q : AddSubmonoid (Fin (r₁ + b) → ℤ)} {Q₁ : AddSubmonoid (Fin r₁ → ℤ)}
  (hQ : IsProdNatOrthant Q Q₁) (c : ℕ)

noncomputable def toSplitMonoidHom : Multiplicative Q →* ToricPolynomialRing k Q₁ (c + b) where
  toFun x := C (AddMonoidAlgebra.single (truncate hQ x.toAdd) 1) *
    ∏ j : Fin b, X (Fin.natAdd c j) ^ (x.toAdd.1 (Fin.natAdd r₁ j)).toNat
  map_one' := by
    have : truncate hQ (0 : Q) = 0 := Subtype.ext (by funext i; simp [truncate])
    simp [this, ← AddMonoidAlgebra.one_def]
  map_mul' x y := by
    rw [toAdd_mul, truncate_add, ← mul_one (1 : k), ← AddMonoidAlgebra.single_mul_single, map_mul]
    have h : ∀ j : Fin b, ((x.toAdd + y.toAdd).1 (Fin.natAdd r₁ j)).toNat =
        (x.toAdd.1 (Fin.natAdd r₁ j)).toNat + (y.toAdd.1 (Fin.natAdd r₁ j)).toNat := fun j => by
      rw [AddMemClass.coe_add, Pi.add_apply, Int.toNat_add (natAdd_coord_nonneg hQ _ j) (natAdd_coord_nonneg hQ _ j)]
    simp only [h, pow_add, Finset.prod_mul_distrib]
    ring

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitToricChart
