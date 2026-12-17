import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.HomogeneousCoordinates
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

namespace ExistsClosedEmbeddingIntoAmbient
open MvPolynomial

variable {Λ : Type u} [CommRing Λ] [IsDomain Λ] {N : ℕ} {K : Type u} [Field K] [Algebra Λ K]
  (s : Fin (N + 1) → K)

noncomputable def homogeneousCoordinatePolynomials (Λ : Type u) [CommRing Λ] (N : ℕ) : Fin (N + 1) → AffinePolynomialRing Λ N := Fin.cons 1 X

theorem homogeneousCoordinates_eq (i : Fin (N + 1)) : homogeneousCoordinates Λ N i = algebraMap (AffinePolynomialRing Λ N) (PolynomialFractionField Λ N) (homogeneousCoordinatePolynomials Λ N i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [homogeneousCoordinatePolynomials]
  · simp [homogeneousCoordinatePolynomials]

noncomputable def evalDehomogenized : AffinePolynomialRing Λ N →ₐ[Λ] K := aeval (fun i => s i.succ / s 0)

theorem evalDehomogenized_homogeneousCoordinatePolynomials (hs : ∀ a, s a ≠ 0) (i : Fin (N + 1)) : evalDehomogenized s (homogeneousCoordinatePolynomials Λ N i) = s i / s 0 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [homogeneousCoordinatePolynomials, hs 0]
  · simp [homogeneousCoordinatePolynomials, evalDehomogenized]

theorem algebraMap_ne_zero_of_evalDehomogenized_ne_zero {b : AffinePolynomialRing Λ N} (hb : evalDehomogenized s b ≠ 0) : algebraMap (AffinePolynomialRing Λ N) (PolynomialFractionField Λ N) b ≠ 0 := by
  intro h
  apply hb
  rw [(map_eq_zero_iff _ algebraMap_affinePolynomialRing_injective).1 h, map_zero]

noncomputable def localizationAtKernel : Subalgebra Λ (PolynomialFractionField Λ N) where
  carrier := {x | ∃ a b : AffinePolynomialRing Λ N, evalDehomogenized s b ≠ 0 ∧ x = algebraMap _ _ a / algebraMap _ _ b}
  mul_mem' := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨c, d, hd, rfl⟩
    refine ⟨a * c, b * d, by rw [map_mul]; exact mul_ne_zero hb hd, ?_⟩
    rw [map_mul, map_mul, div_mul_div_comm]
  add_mem' := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨c, d, hd, rfl⟩
    refine ⟨a * d + c * b, b * d, by rw [map_mul]; exact mul_ne_zero hb hd, ?_⟩
    have := algebraMap_ne_zero_of_evalDehomogenized_ne_zero s hb
    have := algebraMap_ne_zero_of_evalDehomogenized_ne_zero s hd
    rw [map_add, map_mul, map_mul, map_mul]
    field_simp
  algebraMap_mem' := by
    intro r
    refine ⟨C r, 1, by simp, ?_⟩
    rw [map_one, div_one, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

noncomputable def residue (x : PolynomialFractionField Λ N) : K := by
  classical
  exact if h : x ∈ localizationAtKernel s then evalDehomogenized s (Classical.choose h) / evalDehomogenized s (Classical.choose (Classical.choose_spec h)) else 0

theorem evalDehomogenized_div_eq_of_div_eq {a b a' b' : AffinePolynomialRing Λ N} (hb : evalDehomogenized s b ≠ 0) (hb' : evalDehomogenized s b' ≠ 0)
    (h : algebraMap (AffinePolynomialRing Λ N) (PolynomialFractionField Λ N) a / algebraMap _ _ b = algebraMap _ _ a' / algebraMap _ _ b') :
    evalDehomogenized s a / evalDehomogenized s b = evalDehomogenized s a' / evalDehomogenized s b' := by
  have h1 := algebraMap_ne_zero_of_evalDehomogenized_ne_zero s hb
  have h2 := algebraMap_ne_zero_of_evalDehomogenized_ne_zero s hb'
  have e : algebraMap (AffinePolynomialRing Λ N) (PolynomialFractionField Λ N) (a * b') = algebraMap (AffinePolynomialRing Λ N) (PolynomialFractionField Λ N) (a' * b) := by
    rw [map_mul, map_mul]
    field_simp at h
    linear_combination h
  have e2 := congrArg (evalDehomogenized s) (algebraMap_affinePolynomialRing_injective e)
  rw [map_mul, map_mul] at e2
  field_simp
  linear_combination e2

theorem residue_eq_div {x : PolynomialFractionField Λ N} {a b : AffinePolynomialRing Λ N} (hb : evalDehomogenized s b ≠ 0)
    (hx : x = algebraMap (AffinePolynomialRing Λ N) (PolynomialFractionField Λ N) a / algebraMap _ _ b) : residue s x = evalDehomogenized s a / evalDehomogenized s b := by
  have h : x ∈ localizationAtKernel s := ⟨a, b, hb, hx⟩
  unfold residue
  rw [dif_pos h]
  have hs := Classical.choose_spec (Classical.choose_spec h)
  exact evalDehomogenized_div_eq_of_div_eq s hs.1 hb (hs.2.symm.trans hx)

theorem residue_add {x y : PolynomialFractionField Λ N} (hx : x ∈ localizationAtKernel s) (hy : y ∈ localizationAtKernel s) : residue s (x + y) = residue s x + residue s y := by
  obtain ⟨a, b, hb, rfl⟩ := hx
  obtain ⟨c, d, hd, rfl⟩ := hy
  have h1 := algebraMap_ne_zero_of_evalDehomogenized_ne_zero s hb
  have h2 := algebraMap_ne_zero_of_evalDehomogenized_ne_zero s hd
  rw [residue_eq_div s hb rfl, residue_eq_div s hd rfl, residue_eq_div s (b := b * d) (a := a * d + c * b)
    (by rw [map_mul]; exact mul_ne_zero hb hd) (by rw [map_add, map_mul, map_mul, map_mul]; field_simp)]
  rw [map_add, map_mul, map_mul, map_mul]
  field_simp

theorem residue_mul {x y : PolynomialFractionField Λ N} (hx : x ∈ localizationAtKernel s) (hy : y ∈ localizationAtKernel s) : residue s (x * y) = residue s x * residue s y := by
  obtain ⟨a, b, hb, rfl⟩ := hx
  obtain ⟨c, d, hd, rfl⟩ := hy
  rw [residue_eq_div s hb rfl, residue_eq_div s hd rfl, residue_eq_div s (b := b * d) (a := a * c)
    (by rw [map_mul]; exact mul_ne_zero hb hd) (by rw [map_mul, map_mul, div_mul_div_comm])]
  rw [map_mul, map_mul, div_mul_div_comm]

theorem residue_algebraMap (r : Λ) : residue (Λ := Λ) (N := N) s (algebraMap Λ (PolynomialFractionField Λ N) r) = algebraMap Λ K r := by
  rw [residue_eq_div s (a := C r) (b := 1) (by simp)
    (by rw [map_one, div_one, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply])]
  simp [evalDehomogenized]

theorem residue_one : residue (Λ := Λ) (N := N) s 1 = 1 := by simpa using residue_algebraMap (Λ := Λ) (N := N) s (1 : Λ)

noncomputable def residueAlgHom : localizationAtKernel (Λ := Λ) (N := N) s →ₐ[Λ] K where
  toFun x := residue s (x : PolynomialFractionField Λ N)
  map_one' := residue_one (Λ := Λ) (N := N) s
  map_mul' x y := residue_mul s x.2 y.2
  map_zero' := by
    show residue s (0 : PolynomialFractionField Λ N) = 0
    simpa using (residue_algebraMap (Λ := Λ) (N := N) s (0 : Λ))
  map_add' x y := residue_add s x.2 y.2
  commutes' r := by
    show residue s (algebraMap Λ (PolynomialFractionField Λ N) r) = _
    exact residue_algebraMap s r

theorem residueAlgHom_apply (x : localizationAtKernel (Λ := Λ) (N := N) s) : residueAlgHom s x = residue s (x : PolynomialFractionField Λ N) := rfl

end ExistsClosedEmbeddingIntoAmbient
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
