import Desingularization.FunctorialResolution.OrbitSeparation.LocalizedQuotientPoints
import Desingularization.FunctorialResolution.OrbitSeparation.WordRepresentations
universe u

namespace Desingularization.FunctorialResolution.OrbitSeparation

open Desingularization.FunctorialResolution.GroupoidSmoothness TensorProduct Matrix

noncomputable section

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] {r P d : ℕ}

def wordFunction (ρs : Fin P → R) (i : Fin (wordIndexCount r P d)) : FrameGroupoidRing k R r := wordElement ρs ((wordIndexEquiv r P d).symm i)

lemma apply_wordFunction_eq_sum_weightedWordAction (e' : Fin r → ℕ) (ρs : Fin P → R) {D : Type u} [CommRing D] (y z : FrameGroupoidRing k R r →+* D)
    (htg : pointTarget z = pointTarget y) (v : D) (M : Matrix (Fin r) (Fin r) D)
    (hm : pointMatrix z = diagonal (fun i => v ^ e' i) * pointMatrix y * M) (j : Fin (wordIndexCount r P d)) :
    z (wordFunction ρs j) = ∑ i, weightedWordAction e' M v i j * y (wordFunction ρs i) := by
  obtain ⟨q, rfl⟩ := (wordIndexEquiv r P d).surjective j
  simp only [wordFunction, Equiv.symm_apply_apply, apply_wordElement, htg, hm, wordValue_diagonal_mul_mul]
  rw [← (wordIndexEquiv r P d).sum_comp]
  simp only [Equiv.symm_apply_apply, weightedWordAction, Matrix.submatrix_apply, weightedWordActionOnPairs,
    weightActionOnPairs, Matrix.mul_diagonal, wordActionOnPairs, Fintype.sum_prod_type_right, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  ring

variable [IsDomain R]

def IsKernelPoint (I : Ideal (FrameGroupoidRing k R r)) (f₀ : R) (ρs : Fin P → R) {D : Type u} [CommRing D] (σ : R →+* D)
    (c : Fin (wordIndexCount r P d) → D) : Prop :=
  ∀ (D' : Type u) [CommRing D'] [Algebra D D'] (y : FrameGroupoidRing k R r →+* D'), IsPointOf (separablePart k R r I) y →
    pointSource y = (algebraMap D D').comp σ → IsUnit (y (targetMap k R r f₀)) →
      ∑ i, algebraMap D D' (c i) * y (wordFunction ρs i) = 0

lemma isKernelPoint_transport (I : Ideal (FrameGroupoidRing k R r)) (f₀ : R) (ρs : Fin P → R) {D : Type u} [CommRing D]
    (σ σ' : R →+* D) (T : Matrix (Fin (wordIndexCount r P d)) (Fin (wordIndexCount r P d)) D)
    (hT : ∀ (D' : Type u) [CommRing D'] [Algebra D D'] (y : FrameGroupoidRing k R r →+* D'), IsPointOf (separablePart k R r I) y →
      pointSource y = (algebraMap D D').comp σ' → IsUnit (y (targetMap k R r f₀)) →
      ∃ z : FrameGroupoidRing k R r →+* D', IsPointOf (separablePart k R r I) z ∧ pointSource z = (algebraMap D D').comp σ ∧
        IsUnit (z (targetMap k R r f₀)) ∧ ∀ j, z (wordFunction ρs j) = ∑ i, algebraMap D D' (T i j) * y (wordFunction ρs i))
    (c : Fin (wordIndexCount r P d) → D) (hc : IsKernelPoint I f₀ ρs σ c) : IsKernelPoint I f₀ ρs σ' (T *ᵥ c) := by
  intro D' _ _ y hy hs hu
  obtain ⟨z, hz, hzs, hzu, hzw⟩ := hT D' y hy hs hu
  have h0 := hc D' z hz hzs hzu
  simp only [hzw, Finset.mul_sum] at h0
  rw [Finset.sum_comm] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma mem_range_iff_isKernelPoint (I : Ideal (FrameGroupoidRing k R r)) (f₀ : R) (ρs : Fin P → R) {B : Type u} [CommRing B] [Algebra R B]
    (toB' : FrameGroupoidRing k R r →+* B) (hsB : ∀ x, algebraMap R B x = toB' (sourceMap k R r x))
    (hJ : IsPointOf (separablePart k R r I) toB') (htB : IsUnit (toB' (targetMap k R r f₀)))
    (hfac : ∀ (D' : Type u) [CommRing D'] (y : FrameGroupoidRing k R r →+* D'), IsPointOf (separablePart k R r I) y →
      IsUnit (y (sourceMap k R r f₀)) → IsUnit (y (targetMap k R r f₀)) → ∃ yb : B →+* D', ∀ z, yb (toB' z) = y z)
    {dl : ℕ} (Kb : Matrix (Fin (wordIndexCount r P d)) (Fin dl) R) (a₁ : R)
    (hflat : ∀ (D : Type u) [CommRing D] [Algebra R D], IsUnit (algebraMap R D a₁) → ∀ c : Fin (wordIndexCount r P d) → D,
      (c ∈ LinearMap.range (Kb.map (algebraMap R D)).mulVecLin ↔
        ∑ i, c i ⊗ₜ[R] toB' (wordFunction (k := k) ρs i) = 0))
    {D : Type u} [CommRing D] (σ : R →+* D) (hσ : IsUnit (σ a₁)) (hσf : IsUnit (σ f₀))
    (c : Fin (wordIndexCount r P d) → D) :
    c ∈ LinearMap.range (Kb.map σ).mulVecLin ↔ IsKernelPoint I f₀ ρs σ c := by
  letI : Algebra R D := σ.toAlgebra
  have hσa : algebraMap R D = σ := rfl
  have key := hflat D (by rw [hσa]; exact hσ) c
  rw [hσa] at key
  rw [key]
  constructor
  · intro h0 D' _ _ y hy hs hu
    have hsu : IsUnit (y (sourceMap k R r f₀)) := by
      have e : y (sourceMap k R r f₀) = pointSource y f₀ := rfl
      rw [e, hs]
      exact hσf.map (algebraMap D D')
    obtain ⟨yb, hyb⟩ := hfac D' y hy hsu hu
    letI : Algebra R D' := ((algebraMap D D').comp σ).toAlgebra
    let f : D →ₐ[R] D' := { algebraMap D D' with commutes' := fun x => rfl }
    let g : B →ₐ[R] D' :=
      { yb with
        commutes' := fun x => by
          change yb (algebraMap R B x) = (algebraMap D D') (σ x)
          rw [hsB, hyb]
          exact congrArg (fun φ : R →+* D' => φ x) hs }
    have h1 := congrArg (Algebra.TensorProduct.productMap f g) h0
    rw [map_sum, map_zero] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.TensorProduct.productMap_apply_tmul]
    change algebraMap D D' (c i) * y (wordFunction (k := k) ρs i) =
      algebraMap D D' (c i) * yb (toB' (wordFunction (k := k) ρs i))
    rw [hyb]
  · intro h
    let y : FrameGroupoidRing k R r →+* D ⊗[R] B :=
      (Algebra.TensorProduct.includeRight : B →ₐ[R] D ⊗[R] B).toRingHom.comp toB'
    have hy : IsPointOf (separablePart k R r I) y := by
      intro a ha
      have ha' := hJ ha
      rw [RingHom.mem_ker] at ha' ⊢
      simp [y, ha']
    have hys : pointSource y = (algebraMap D (D ⊗[R] B)).comp σ := by
      ext x
      change (Algebra.TensorProduct.includeRight : B →ₐ[R] D ⊗[R] B) (toB' (sourceMap k R r x)) =
        algebraMap D (D ⊗[R] B) (σ x)
      rw [← hsB, Algebra.TensorProduct.includeRight_apply, ← Algebra.TensorProduct.tmul_one_eq_one_tmul,
        Algebra.TensorProduct.algebraMap_apply]
      rfl
    have hyu : IsUnit (y (targetMap k R r f₀)) := htB.map (Algebra.TensorProduct.includeRight : B →ₐ[R] D ⊗[R] B)
    have hk := h (D ⊗[R] B) y hy hys hyu
    simpa [y, Algebra.TensorProduct.tmul_mul_tmul] using hk

end

end Desingularization.FunctorialResolution.OrbitSeparation
