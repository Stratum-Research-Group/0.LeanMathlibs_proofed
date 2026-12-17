import Desingularization.FunctorialResolution.OrbitSeparation.KernelPoints
universe u

namespace Desingularization.FunctorialResolution.OrbitSeparation

open Desingularization.FunctorialResolution.GroupoidSmoothness Matrix

noncomputable section

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] {r P d : ℕ}

lemma isUnit_det_pointMatrix {D : Type u} [CommRing D] (y : FrameGroupoidRing k R r →+* D) : IsUnit (pointMatrix y).det := by
  have hG : IsUnit (GroupoidSmoothness.genericMatrix k R r).det := by
    have h := IsLocalization.Away.algebraMap_isUnit (S := FrameGroupoidRing k R r) (genericMatrixPolynomial k R r).det
    rw [RingHom.map_det] at h
    exact h
  have h := hG.map y
  rw [RingHom.map_det] at h
  exact h

lemma pointMatrix_comp {D D' : Type u} [CommRing D] [CommRing D'] (φ : D →+* D') (x : FrameGroupoidRing k R r →+* D) :
    pointMatrix (φ.comp x) = (pointMatrix x).map φ := by
  ext i j
  rfl

lemma isPoint_comp {D D' : Type u} [CommRing D] [CommRing D'] (φ : D →+* D') {J : Ideal (FrameGroupoidRing k R r)}
    {x : FrameGroupoidRing k R r →+* D} (hx : IsPointOf J x) : IsPointOf J (φ.comp x) := by
  intro a ha
  have h : a ∈ RingHom.ker x := hx ha
  rw [RingHom.mem_ker] at h ⊢
  rw [RingHom.comp_apply, h, map_zero]

lemma isUnit_det_diagonal_unit_pow (e' : Fin r → ℕ) {D : Type u} [CommRing D] (w : Dˣ) :
    IsUnit (diagonal fun i => (w : D) ^ e' i).det := by
  rw [det_diagonal]
  exact Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one (fun i _ => w.isUnit.pow _)

variable [IsDomain R]

lemma isKernelPoint_wordAction_of_isPoint (I : Ideal (FrameGroupoidRing k R r)) (f₀ : R) (ρs : Fin P → R)
    (hgrp : IsSubgroupoidAway k R r f₀ (separablePart k R r I)) {D : Type u} [CommRing D] (x : FrameGroupoidRing k R r →+* D)
    (hx : IsPointOf (separablePart k R r I) x) (hxs : IsUnit (pointSource x f₀)) (hxt : IsUnit (pointTarget x f₀))
    (c : Fin (wordIndexCount r P d) → D) (hc : IsKernelPoint I f₀ ρs (pointSource x) c) :
    IsKernelPoint I f₀ ρs (pointTarget x) ((wordAction (pointMatrix x) : Matrix (Fin (wordIndexCount r P d)) (Fin (wordIndexCount r P d)) D) *ᵥ c) := by
  refine isKernelPoint_transport I f₀ ρs (pointSource x) (pointTarget x) (wordAction (pointMatrix x)) ?_ c hc
  intro D' _ _ y hy hys hyt
  obtain ⟨-, hcomp, -⟩ := hgrp
  have hx' : IsPointOf (separablePart k R r I) ((algebraMap D D').comp x) := isPoint_comp _ hx
  have htx : pointTarget ((algebraMap D D').comp x) = pointSource y := hys.symm
  have hk : ∀ a : k, pointSource ((algebraMap D D').comp x) (algebraMap k R a) = pointTarget y (algebraMap k R a) := by
    intro a
    rw [source_algebraMap_eq_target, htx, source_algebraMap_eq_target]
  have hdet : IsUnit (pointMatrix y * pointMatrix ((algebraMap D D').comp x)).det := by
    rw [det_mul]
    exact (isUnit_det_pointMatrix y).mul (isUnit_det_pointMatrix _)
  refine ⟨mkPoint (pointSource ((algebraMap D D').comp x)) (pointTarget y) hk _ hdet, ?_, ?_, ?_, ?_⟩
  · exact hcomp D' ((algebraMap D D').comp x) y _ (hxs.map (algebraMap D D')) (hxt.map (algebraMap D D')) hyt htx (source_mkPoint _ _ _ _ _)
      (target_mkPoint _ _ _ _ _) (matrix_mkPoint _ _ _ _ _) hx' hy
  · exact source_mkPoint _ _ _ _ _
  · show IsUnit (pointTarget (mkPoint (pointSource ((algebraMap D D').comp x)) (pointTarget y) hk _ hdet) f₀)
    rw [target_mkPoint]
    exact hyt
  · intro j
    have hm : pointMatrix (mkPoint (pointSource ((algebraMap D D').comp x)) (pointTarget y) hk _ hdet) =
        diagonal (fun i => (1 : D') ^ (fun _ => 0 : Fin r → ℕ) i) * pointMatrix y * pointMatrix ((algebraMap D D').comp x) := by
      rw [matrix_mkPoint]
      simp
    rw [apply_wordFunction_eq_sum_weightedWordAction (fun _ => 0) ρs y _ (target_mkPoint _ _ _ _ _) 1 _ hm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [weightedWordAction_eq, weightAction_one, mul_one, pointMatrix_comp, ← wordAction_map]
    rfl

lemma isKernelPoint_weightedWordAction_diagonal (I : Ideal (FrameGroupoidRing k R r)) (f₀ : R) (ρs : Fin P → R) (e' : Fin r → ℕ)
    (hth : IsStableUnderWeightConjugation k R r e' I) {D : Type u} [CommRing D] (σ : R →+* D) (w : Dˣ)
    (c : Fin (wordIndexCount r P d) → D) (hc : IsKernelPoint I f₀ ρs σ c) :
    IsKernelPoint I f₀ ρs σ ((weightedWordAction e' (diagonal fun i => ((w⁻¹ : Dˣ) : D) ^ e' i) (w : D) :
      Matrix (Fin (wordIndexCount r P d)) (Fin (wordIndexCount r P d)) D) *ᵥ c) := by
  refine isKernelPoint_transport I f₀ ρs σ σ _ ?_ c hc
  intro D' _ _ y hy hys hyt
  let u : D'ˣ := Units.map (algebraMap D D').toMonoidHom w
  have hdet : IsUnit ((diagonal fun i => (u : D') ^ e' i) * pointMatrix y * diagonal fun i => ((u⁻¹ : D'ˣ) : D') ^ e' i).det := by
    rw [det_mul, det_mul]
    exact ((isUnit_det_diagonal_unit_pow e' u).mul (isUnit_det_pointMatrix y)).mul (isUnit_det_diagonal_unit_pow e' u⁻¹)
  refine ⟨mkPoint (pointSource y) (pointTarget y) (source_algebraMap_eq_target y) _ hdet, ?_, ?_, ?_, ?_⟩
  · exact hth D' u y _ hy (source_mkPoint _ _ _ _ _) (target_mkPoint _ _ _ _ _) (matrix_mkPoint _ _ _ _ _)
  · rw [source_mkPoint]
    exact hys
  · show IsUnit (pointTarget (mkPoint (pointSource y) (pointTarget y) (source_algebraMap_eq_target y) _ hdet) f₀)
    rw [target_mkPoint]
    exact hyt
  · intro j
    rw [apply_wordFunction_eq_sum_weightedWordAction e' ρs y _ (target_mkPoint _ _ _ _ _) (u : D') _ (matrix_mkPoint _ _ _ _ _)]
    have hM : (diagonal fun i => ((w⁻¹ : Dˣ) : D) ^ e' i).map (algebraMap D D') =
        diagonal fun i => ((u⁻¹ : D'ˣ) : D') ^ e' i := by
      rw [Matrix.diagonal_map (map_zero _)]
      congr 1
      funext i
      simp [u, map_pow]
    have hv : algebraMap D D' (w : D) = (u : D') := rfl
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hM, ← hv, ← weightedWordAction_map]
    rfl

end

end Desingularization.FunctorialResolution.OrbitSeparation
