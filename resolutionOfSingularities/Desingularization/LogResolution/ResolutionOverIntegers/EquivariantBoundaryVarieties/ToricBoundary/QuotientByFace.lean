import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricPolynomialRingNoetherian
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
universe u

section
variable {k : Type u} [CommRing k] {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}

theorem monomial_mem_of_mem_nonUnitExponents {T : Type u} [CommRing T] [Algebra (AddMonoidAlgebra k Q) T] {w : Ideal T}
    (q : Q) (hq : (q : Fin r → ℤ) ∈ nonUnitExponents k Q T w) : monomial k Q T q ∈ w := by
  by_contra hn
  exact hq.2 ⟨q.2, hn⟩

theorem monomialIdeal_nonUnitExponents_le {T : Type u} [CommRing T] [Algebra (AddMonoidAlgebra k Q) T] (w : Ideal T) :
    monomialIdeal k Q T (nonUnitExponents k Q T w) ≤ w := by
  rw [monomialIdeal, Ideal.span_le]
  rintro _ ⟨q, hq, rfl⟩
  exact monomial_mem_of_mem_nonUnitExponents q hq

theorem sdiff_unitFaceSubmonoid_eq_nonUnitExponents (T : Type u) [CommRing T] [Algebra (AddMonoidAlgebra k Q) T] (w : Ideal T) [w.IsPrime] :
    (Q : Set (Fin r → ℤ)) \ (unitFaceSubmonoid k Q T w : Set (Fin r → ℤ)) = nonUnitExponents k Q T w := rfl

end

section
variable {k : Type u} [CommRing k] {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {c : ℕ} {p : k}

noncomputable def quotientFaceEquiv (k : Type u) [CommRing k] (Q : AddSubmonoid (Fin r → ℤ)) (p : k) (c : ℕ)
    (G : AddSubmonoid (Fin r → ℤ)) (hG : IsFace Q G) :
    ToricPolynomialRing k Q c ⧸ primeMonomialIdeal k Q p (ToricPolynomialRing k Q c) ((Q : Set (Fin r → ℤ)) \ G) ≃+*
      MvPolynomial (Fin c) (AddMonoidAlgebra (k ⧸ Ideal.span {p}) G) :=
  (Ideal.quotEquivOfEq (ker_facePolyProjection k Q p G c hG).symm).trans
    (RingHom.quotientKerEquivOfSurjective (facePolyProjection_surjective k Q p G c hG))

theorem quotientFaceEquiv_mk (G : AddSubmonoid (Fin r → ℤ)) (hG : IsFace Q G) (x : ToricPolynomialRing k Q c) :
    quotientFaceEquiv k Q p c G hG (Ideal.Quotient.mk _ x) = facePolyProjection k Q p G c hG x := rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim
