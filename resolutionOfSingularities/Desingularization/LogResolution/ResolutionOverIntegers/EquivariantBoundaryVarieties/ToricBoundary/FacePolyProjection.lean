import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FaceProjection
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
universe u

section
variable (k : Type u) [CommRing k] {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (p : k)

noncomputable def primeMonomialIdeal (T : Type u) [CommRing T] [Algebra (AddMonoidAlgebra k Q) T] (E : Set (Fin r → ℤ)) :
    Ideal T :=
  Ideal.span {const k Q T p} ⊔ monomialIdeal k Q T E

theorem map_primeMonomialIdeal (T T' : Type u) [CommRing T] [CommRing T'] [Algebra (AddMonoidAlgebra k Q) T]
    [Algebra (AddMonoidAlgebra k Q) T'] [Algebra T T'] [IsScalarTower (AddMonoidAlgebra k Q) T T']
    (E : Set (Fin r → ℤ)) :
    (primeMonomialIdeal k Q p T E).map (algebraMap T T') = primeMonomialIdeal k Q p T' E := by
  rw [primeMonomialIdeal, primeMonomialIdeal, Ideal.map_sup, monomialIdeal, monomialIdeal, Ideal.map_span, Ideal.map_span, Set.image_singleton]
  congr 2
  · simp [const, ← IsScalarTower.algebraMap_apply]
  · ext t
    simp only [Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨q, hq, by simp [monomial, ← IsScalarTower.algebraMap_apply]⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, ⟨q, hq, rfl⟩, by simp [monomial, ← IsScalarTower.algebraMap_apply]⟩

variable (G : AddSubmonoid (Fin r → ℤ)) (c : ℕ)

noncomputable def facePolyProjection (hG : IsFace Q G) :
    ToricPolynomialRing k Q c →+* MvPolynomial (Fin c) (AddMonoidAlgebra (k ⧸ Ideal.span {p}) G) :=
  MvPolynomial.map (faceProjection k Q p G hG)

theorem facePolyProjection_surjective (hG : IsFace Q G) : Function.Surjective (facePolyProjection k Q p G c hG) :=
  MvPolynomial.map_surjective _ (faceProjection_surjective k Q p G hG)

theorem ker_facePolyProjection (hG : IsFace Q G) :
    RingHom.ker (facePolyProjection k Q p G c hG) = primeMonomialIdeal k Q p (ToricPolynomialRing k Q c) ((Q : Set (Fin r → ℤ)) \ G) := by
  rw [facePolyProjection, MvPolynomial.ker_map, ker_faceProjection, ← map_primeMonomialIdeal k Q p (AddMonoidAlgebra k Q) (ToricPolynomialRing k Q c)]
  rfl

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim
