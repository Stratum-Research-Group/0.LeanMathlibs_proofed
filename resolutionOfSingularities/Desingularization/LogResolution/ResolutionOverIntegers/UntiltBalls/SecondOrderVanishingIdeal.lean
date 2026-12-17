import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.CotangentIndependenceCriteria
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.Frobenius
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FrobeniusSecondOrderVanishing

open MvPolynomial

variable {N : ℕ} {A : Type*} [CommRing A]

def secondOrderVanishingIdeal (j : IntMvPolynomial N →+* A) (ξ : A) : Ideal (IntMvPolynomial N) where
  carrier := {x | j x ∈ Ideal.span {ξ * ξ} ∧ ∀ i, j (pderiv i x) ∈ Ideal.span {ξ}}
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨by rw [map_add]; exact Ideal.add_mem _ hx1 hy1, fun i => ?_⟩
    rw [map_add, map_add]; exact Ideal.add_mem _ (hx2 i) (hy2 i)
  zero_mem' := ⟨by simp, fun i => by simp⟩
  smul_mem' := by
    rintro r x ⟨hx1, hx2⟩
    have hxξ : j x ∈ Ideal.span {ξ} := by
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hx1
      exact Ideal.mem_span_singleton'.2 ⟨a * ξ, by rw [← ha]; ring⟩
    refine ⟨by rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx1, fun i => ?_⟩
    rw [smul_eq_mul, pderiv_mul, map_add, map_mul, map_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hxξ) (Ideal.mul_mem_left _ _ (hx2 i))

theorem sq_le_of_forall_map_mem_span (j : IntMvPolynomial N →+* A) (ξ : A) (u : Ideal (IntMvPolynomial N)) (hu : ∀ x ∈ u, j x ∈ Ideal.span {ξ}) :
    u ^ 2 ≤ secondOrderVanishingIdeal j ξ := by
  rw [pow_two, Ideal.mul_le]
  intro a ha b hb
  obtain ⟨a', ha'⟩ := Ideal.mem_span_singleton'.1 (hu a ha)
  obtain ⟨b', hb'⟩ := Ideal.mem_span_singleton'.1 (hu b hb)
  refine ⟨Ideal.mem_span_singleton'.2 ⟨a' * b', by rw [map_mul, ← ha', ← hb']; ring⟩, fun i => ?_⟩
  show j (pderiv i (a * b)) ∈ Ideal.span {ξ}
  rw [pderiv_mul, map_add, map_mul, map_mul]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hu b hb)) (Ideal.mul_mem_right _ _ (hu a ha))

theorem sum_mul_mem_span_of_sum_mul_mem_sq [IsDomain A] {c : ℕ} (j : IntMvPolynomial N →+* A) (ξ : A) (hξ : ξ ≠ 0) (u : Ideal (IntMvPolynomial N))
    (hu : ∀ x ∈ u, j x ∈ Ideal.span {ξ}) (F lam : Fin c → IntMvPolynomial N) (a : Fin c → A)
    (ha : ∀ k, j (F k) = a k * ξ) (hrel : ∑ k, lam k * F k ∈ u ^ 2) :
    (∑ k, j (lam k) * a k ∈ Ideal.span {ξ}) ∧
      ∀ i, ∑ k, j (lam k) * j (pderiv i (F k)) ∈ Ideal.span {ξ} := by
  obtain ⟨h1, h2⟩ := sq_le_of_forall_map_mem_span j ξ u hu hrel
  constructor
  · obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 h1
    have e : j (∑ k, lam k * F k) = (∑ k, j (lam k) * a k) * ξ := by
      simp only [map_sum, map_mul, ha, Finset.sum_mul, mul_assoc]
    rw [e, ← mul_assoc] at ht
    exact Ideal.mem_span_singleton'.2 ⟨t, mul_right_cancel₀ hξ ht⟩
  · intro i
    have e : j (pderiv i (∑ k, lam k * F k)) =
        (∑ k, j (pderiv i (lam k)) * a k) * ξ + ∑ k, j (lam k) * j (pderiv i (F k)) := by
      simp only [map_sum, pderiv_mul, map_add, map_mul, ha, Finset.sum_add_distrib, Finset.sum_mul,
        mul_assoc]
    have h3 := h2 i
    rw [e] at h3
    have h4 : (∑ k, j (pderiv i (lam k)) * a k) * ξ ∈ Ideal.span {ξ} :=
      Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self ξ)
    simpa using (Ideal.sub_mem _ h3 h4)

theorem det_submatrix_eq_zero_of_sum_mul_rows_eq_zero {R : Type*} [CommRing R] [IsDomain R] {c m : ℕ} (μ : Fin c → R) (hμ : μ ≠ 0)
    (W : Fin c → Fin m → R) (hW : ∀ k, ∑ l, μ l * W l k = 0) (e : Fin c ↪ Fin m) :
    Matrix.det (Matrix.of fun l k => W l (e k)) = 0 := by
  classical
  refine Matrix.exists_vecMul_eq_zero_iff.1 ⟨μ, hμ, ?_⟩
  funext k
  simpa [Matrix.vecMul, dotProduct] using hW (e k)

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FrobeniusSecondOrderVanishing
