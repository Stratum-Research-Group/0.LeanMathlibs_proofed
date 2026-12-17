import LargeCharacteristic.Excellent.Defs
import LargeCharacteristic.Excellent.FiniteTypeStable

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

namespace LargeCharacteristic

namespace Excellent

theorem baseField_exists_hom {p : ℕ} [Fact p.Prime] {X : Scheme.{u}}
    (h : ((p : ℕ) : Γ(X, ⊤)) = 0) :
    Nonempty (X ⟶ Spec (CommRingCat.of (ULift.{u} (ZMod p)))) := by
  let ψ : ℤ ⧸ Ideal.span {(p : ℤ)} →+* Γ(X, ⊤) :=
    Ideal.Quotient.lift _ (Int.castRingHom Γ(X, ⊤)) fun a ha => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [map_mul, map_natCast, h, mul_zero]
  let φ₀ : ZMod p →+* Γ(X, ⊤) := ψ.comp (Int.quotientSpanNatEquivZMod p).symm.toRingHom
  exact ⟨X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (φ₀.comp (ULift.ringEquiv (R := ZMod p)).toRingHom))⟩

theorem excellentFiniteTypeStable_of_charP {p : ℕ} [Fact p.Prime] (k : Type u) [Field k]
    [CharP k p] : ExcellentFiniteTypeStable k := by
  intro R S _ _ _ _ _ h
  have hp : ((p : ℕ) : R) = 0 := by
    rw [← map_natCast (algebraMap k R), CharP.cast_eq_zero, map_zero]
  exact isExcellentRing_of_finiteType hp h

end Excellent

end LargeCharacteristic

end
