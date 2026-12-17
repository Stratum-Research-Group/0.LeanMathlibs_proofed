import Desingularization.FunctorialResolution.OrbitSeparation.KernelPointTransport
universe u

namespace Desingularization.FunctorialResolution.OrbitSeparation

open Desingularization.FunctorialResolution.GroupoidSmoothness Matrix

noncomputable section

lemma submodule_map_mulVecLin_mul {D : Type*} [CommRing D] {n : ℕ} (A B : Matrix (Fin n) (Fin n) D)
    (S : Submodule D (Fin n → D)) : S.map (A * B).mulVecLin = (S.map B.mulVecLin).map A.mulVecLin := by
  rw [Matrix.mulVecLin_mul, Submodule.map_comp]

lemma submodule_map_mulVecLin_one {D : Type*} [CommRing D] {n : ℕ} (S : Submodule D (Fin n → D)) :
    S.map (1 : Matrix (Fin n) (Fin n) D).mulVecLin = S := by
  rw [Matrix.mulVecLin_one, Submodule.map_id]

lemma columnSpan_mul {D : Type u} [CommRing D] {n dl : ℕ} (A : Matrix (Fin n) (Fin n) D)
    (K : Matrix (Fin n) (Fin dl) D) : columnSpan (A * K) = (columnSpan K).map A.mulVecLin := by
  rw [columnSpan, columnSpan, Matrix.mulVecLin_mul, LinearMap.range_comp]

lemma wordAction_mul_wordAction_inv {r P d : ℕ} {D : Type*} [CommRing D] (g : GL (Fin r) D) :
    (wordAction (g : Matrix (Fin r) (Fin r) D) : Matrix (Fin (wordIndexCount r P d)) (Fin (wordIndexCount r P d)) D) *
      wordAction ((g⁻¹ : GL (Fin r) D) : Matrix (Fin r) (Fin r) D) = 1 := by
  rw [← wordAction_mul, Units.mul_inv, wordAction_one]

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsDomain R] {r P d : ℕ}

private noncomputable def pointWith {D : Type u} [CommRing D] (σ τ : R →+* D)
    (hk : ∀ c : k, σ (algebraMap k R c) = τ (algebraMap k R c)) (M : Matrix (Fin r) (Fin r) D) (hM : IsUnit M.det) :
    FrameGroupoidRing k R r →+* D :=
  letI : Algebra k D := (σ.comp (algebraMap k R)).toAlgebra
  let s : R →ₐ[k] D := { σ with commutes' := fun _ => rfl }
  let t : R →ₐ[k] D := { τ with commutes' := fun c => (hk c).symm }
  let e := MvPolynomial.eval₂Hom (Algebra.TensorProduct.productMap s t).toRingHom fun p : Fin r × Fin r => M p.1 p.2
  IsLocalization.Away.lift (S := FrameGroupoidRing k R r) (genericMatrixPolynomial k R r).det (g := e) (by
    have he : e.mapMatrix (genericMatrixPolynomial k R r) = M := by
      ext i j
      simp [e, genericMatrixPolynomial]
    rw [RingHom.map_det, he]
    exact hM)

private lemma pointWith_apply_algebraMap {D : Type u} [CommRing D] (σ τ : R →+* D)
    (hk : ∀ c : k, σ (algebraMap k R c) = τ (algebraMap k R c)) (M : Matrix (Fin r) (Fin r) D) (hM : IsUnit M.det)
    (q : MvPolynomial (Fin r × Fin r) (TensorProduct k R R)) :
    pointWith σ τ hk M hM (algebraMap _ (FrameGroupoidRing k R r) q) =
      letI : Algebra k D := (σ.comp (algebraMap k R)).toAlgebra
      MvPolynomial.eval₂Hom (Algebra.TensorProduct.productMap ({ σ with commutes' := fun _ => rfl } : R →ₐ[k] D)
        ({ τ with commutes' := fun c => (hk c).symm } : R →ₐ[k] D)).toRingHom (fun p : Fin r × Fin r => M p.1 p.2) q := by
  unfold pointWith
  exact IsLocalization.Away.lift_eq _ _ q

private lemma pointSource_pointWith {D : Type u} [CommRing D] (σ τ : R →+* D)
    (hk : ∀ c : k, σ (algebraMap k R c) = τ (algebraMap k R c)) (M : Matrix (Fin r) (Fin r) D) (hM : IsUnit M.det) :
    pointSource (pointWith σ τ hk M hM) = σ := by
  ext a
  unfold pointSource sourceMap
  simp only [RingHom.comp_apply]
  rw [pointWith_apply_algebraMap]
  simp

private lemma pointTarget_pointWith {D : Type u} [CommRing D] (σ τ : R →+* D)
    (hk : ∀ c : k, σ (algebraMap k R c) = τ (algebraMap k R c)) (M : Matrix (Fin r) (Fin r) D) (hM : IsUnit M.det) :
    pointTarget (pointWith σ τ hk M hM) = τ := by
  ext a
  unfold pointTarget targetMap
  simp only [RingHom.comp_apply]
  rw [pointWith_apply_algebraMap]
  simp

private lemma pointMatrix_pointWith {D : Type u} [CommRing D] (σ τ : R →+* D)
    (hk : ∀ c : k, σ (algebraMap k R c) = τ (algebraMap k R c)) (M : Matrix (Fin r) (Fin r) D) (hM : IsUnit M.det) :
    pointMatrix (pointWith σ τ hk M hM) = M := by
  ext i j
  unfold pointMatrix Desingularization.FunctorialResolution.GroupoidSmoothness.genericMatrix
  simp only [Matrix.map_apply]
  rw [pointWith_apply_algebraMap]
  simp [genericMatrixPolynomial]

lemma exists_arrow_of_wordAction_range_eq (I : Ideal (FrameGroupoidRing k R r)) (f₀ : R) (ρs : Fin P → R) (hgrp : IsSubgroupoidAway k R r f₀ (separablePart k R r I))
    {q : ℕ} (C : Fin q → Fin P × Word r d → R)
    (hgen : Ideal.span (Set.range fun l => ∑ i, sourceMap k R r (C l i) * wordElement (k := k) ρs i) = separablePart k R r I)
    {dl : ℕ} (Kb : Matrix (Fin (wordIndexCount r P d)) (Fin dl) R) (a₁ : R)
    (hkk : ∀ (D : Type u) [CommRing D] (σ : R →+* D), IsUnit (σ a₁) → IsUnit (σ f₀) → ∀ c,
      c ∈ LinearMap.range (Kb.map σ).mulVecLin ↔ IsKernelPoint I f₀ ρs σ c)
    {D : Type u} [CommRing D] [Algebra k D] (σ σ' : R →ₐ[k] D) (h1 : IsUnit (σ a₁)) (h2 : IsUnit (σ f₀))
    (h1' : IsUnit (σ' a₁)) (h2' : IsUnit (σ' f₀)) (m : GL (Fin r) D)
    (hm : (LinearMap.range (Kb.map σ.toRingHom).mulVecLin).map
      (wordAction (m : Matrix (Fin r) (Fin r) D) : Matrix (Fin (wordIndexCount r P d)) (Fin (wordIndexCount r P d)) D).mulVecLin =
        LinearMap.range (Kb.map σ'.toRingHom).mulVecLin) :
    ∃ x : FrameGroupoidRing k R r →ₐ[k] D, IsPointOf (separablePart k R r I) x.toRingHom ∧ pointSource x.toRingHom = σ.toRingHom ∧
      pointTarget x.toRingHom = σ'.toRingHom ∧ pointMatrix x.toRingHom = (m : Matrix (Fin r) (Fin r) D) := by
  have hk : ∀ c : k, σ.toRingHom (algebraMap k R c) = σ'.toRingHom (algebraMap k R c) := by
    intro c
    change σ (algebraMap k R c) = σ' (algebraMap k R c)
    rw [σ.commutes, σ'.commutes]
  have hdet : IsUnit ((m : Matrix (Fin r) (Fin r) D)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit _)
  set x₀ := pointWith σ.toRingHom σ'.toRingHom hk (m : Matrix (Fin r) (Fin r) D) hdet with hx₀
  have hx₀s : pointSource x₀ = σ.toRingHom := pointSource_pointWith _ _ _ _ _
  have hx₀t : pointTarget x₀ = σ'.toRingHom := pointTarget_pointWith _ _ _ _ _
  have hx₀m : pointMatrix x₀ = (m : Matrix (Fin r) (Fin r) D) := pointMatrix_pointWith _ _ _ _ _
  have hk' : ∀ c : k, σ'.toRingHom (algebraMap k R c) = σ'.toRingHom (algebraMap k R c) := fun _ => rfl
  set y₀ := pointWith σ'.toRingHom σ'.toRingHom hk' (1 : Matrix (Fin r) (Fin r) D) (by simp) with hy₀
  have hy₀s : pointSource y₀ = σ'.toRingHom := pointSource_pointWith _ _ _ _ _
  have hy₀t : pointTarget y₀ = σ'.toRingHom := pointTarget_pointWith _ _ _ _ _
  have hy₀m : pointMatrix y₀ = 1 := pointMatrix_pointWith _ _ _ _ _
  have hy₀p : IsPointOf (separablePart k R r I) y₀ :=
    hgrp.1 D y₀ (by rw [hy₀s]; exact h2') (by rw [hy₀s, hy₀t]) hy₀m
  have hval : ∀ j, x₀ (wordFunction ρs j) =
      ∑ i, (wordAction (m : Matrix (Fin r) (Fin r) D) : Matrix (Fin (wordIndexCount r P d)) (Fin (wordIndexCount r P d)) D) i j *
        y₀ (wordFunction ρs i) := by
    intro j
    have := apply_wordFunction_eq_sum_weightedWordAction (k := k) (fun _ => 0) ρs y₀ x₀ (by rw [hx₀t, hy₀t]) 1
      (m : Matrix (Fin r) (Fin r) D) (by rw [hx₀m, hy₀m]; simp) j
    rw [this, weightedWordAction_eq, weightAction_one, Matrix.mul_one]
  have hpt : IsPointOf (separablePart k R r I) x₀ := by
    unfold IsPointOf
    rw [← hgen, Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    let c : Fin (wordIndexCount r P d) → D := fun j => σ (C l ((wordIndexEquiv r P d).symm j))
    have hsum : ∀ (D' : Type u) [CommRing D'] (y : FrameGroupoidRing k R r →+* D') (τ : D →+* D'),
        pointSource y = τ.comp σ.toRingHom →
        y (∑ i, sourceMap k R r (C l i) * wordElement (k := k) ρs i) = ∑ j, τ (c j) * y (wordFunction ρs j) := by
      intro D' _ y τ hy
      rw [map_sum, ← (wordIndexEquiv r P d).symm.sum_comp]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]
      congr 1
      change pointSource y _ = _
      rw [hy]
      rfl
    have hc : IsKernelPoint I f₀ ρs σ.toRingHom c := by
      intro D' _ _ y hy hys _
      rw [← hsum D' y (algebraMap D D') hys]
      have hmem : (∑ i, sourceMap k R r (C l i) * wordElement (k := k) ρs i) ∈ separablePart k R r I := by
        rw [← hgen]; exact Ideal.subset_span ⟨l, rfl⟩
      exact hy hmem
    have hc1 : c ∈ LinearMap.range (Kb.map σ.toRingHom).mulVecLin := (hkk D σ.toRingHom h1 h2 c).mpr hc
    have hc2 : (wordAction (m : Matrix (Fin r) (Fin r) D) : Matrix (Fin (wordIndexCount r P d)) (Fin (wordIndexCount r P d)) D) *ᵥ c ∈
        LinearMap.range (Kb.map σ'.toRingHom).mulVecLin := by
      rw [← hm]
      exact ⟨c, hc1, rfl⟩
    have hc3 := (hkk D σ'.toRingHom h1' h2' _).mp hc2 D y₀ hy₀p (by rw [hy₀s, Algebra.algebraMap_self, RingHom.id_comp])
      (by change IsUnit (pointTarget y₀ f₀); rw [hy₀t]; exact h2')
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at hc3
    rw [SetLike.mem_coe, RingHom.mem_ker, hsum D x₀ (RingHom.id D) (by rw [hx₀s, RingHom.id_comp])]
    simp only [RingHom.id_apply, hval, Finset.mul_sum]
    rw [Finset.sum_comm, ← hc3]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hcomm : ∀ c : k, x₀ (algebraMap k (FrameGroupoidRing k R r) c) = algebraMap k D c := by
    intro c
    rw [algebraMap_pairCoordinateRing]
    change pointSource x₀ (algebraMap k R c) = _
    rw [hx₀s]
    exact σ.commutes c
  refine ⟨{ x₀ with commutes' := hcomm }, hpt, hx₀s, hx₀t, hx₀m⟩

lemma wordAction_range_eq_of_arrow (I : Ideal (FrameGroupoidRing k R r)) (f₀ : R) (ρs : Fin P → R) (hgrp : IsSubgroupoidAway k R r f₀ (separablePart k R r I))
    {dl : ℕ} (Kb : Matrix (Fin (wordIndexCount r P d)) (Fin dl) R) (a₁ : R)
    (hkk : ∀ (D : Type u) [CommRing D] (σ : R →+* D), IsUnit (σ a₁) → IsUnit (σ f₀) → ∀ c,
      c ∈ LinearMap.range (Kb.map σ).mulVecLin ↔ IsKernelPoint I f₀ ρs σ c)
    {D : Type u} [CommRing D] (σ σ' : R →+* D) (h1 : IsUnit (σ a₁)) (h2 : IsUnit (σ f₀))
    (h1' : IsUnit (σ' a₁)) (h2' : IsUnit (σ' f₀)) (m : GL (Fin r) D) (x : FrameGroupoidRing k R r →+* D)
    (hx : IsPointOf (separablePart k R r I) x) (hxs : pointSource x = σ) (hxt : pointTarget x = σ') (hxm : pointMatrix x = (m : Matrix (Fin r) (Fin r) D)) :
    (LinearMap.range (Kb.map σ).mulVecLin).map
      (wordAction (m : Matrix (Fin r) (Fin r) D) : Matrix (Fin (wordIndexCount r P d)) (Fin (wordIndexCount r P d)) D).mulVecLin =
      LinearMap.range (Kb.map σ').mulVecLin := by
  have hk : ∀ c : k, σ' (algebraMap k R c) = σ (algebraMap k R c) := by
    intro c
    rw [← hxs, ← hxt]
    change x (targetMap k R r (algebraMap k R c)) = x (sourceMap k R r (algebraMap k R c))
    rw [sourceHom_algebraMap]
  have hdet : IsUnit (((m⁻¹ : GL (Fin r) D) : Matrix (Fin r) (Fin r) D)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit _)
  set z := pointWith σ' σ hk ((m⁻¹ : GL (Fin r) D) : Matrix (Fin r) (Fin r) D) hdet with hz
  have hzs : pointSource z = σ' := pointSource_pointWith _ _ _ _ _
  have hzt : pointTarget z = σ := pointTarget_pointWith _ _ _ _ _
  have hzm : pointMatrix z = ((m⁻¹ : GL (Fin r) D) : Matrix (Fin r) (Fin r) D) := pointMatrix_pointWith _ _ _ _ _
  have hzp : IsPointOf (separablePart k R r I) z := by
    refine hgrp.2.2 D x z (by rw [hxs]; exact h2) (by rw [hxt]; exact h2') (by rw [hzs, hxt]) (by rw [hzt, hxs]) ?_ hx
    rw [hzm, hxm, Units.inv_mul]
  apply le_antisymm
  · rintro _ ⟨c, hc, rfl⟩
    have hk0 : IsKernelPoint I f₀ ρs (pointSource x) c := by
      rw [hxs]; exact (hkk D σ h1 h2 c).mp hc
    have := isKernelPoint_wordAction_of_isPoint (d := d) I f₀ ρs hgrp x hx (by rw [hxs]; exact h2) (by rw [hxt]; exact h2') c hk0
    rw [hxt, hxm] at this
    exact (hkk D σ' h1' h2' _).mpr this
  · intro c hc
    have hk0 : IsKernelPoint I f₀ ρs (pointSource z) c := by
      rw [hzs]; exact (hkk D σ' h1' h2' c).mp hc
    have := isKernelPoint_wordAction_of_isPoint (d := d) I f₀ ρs hgrp z hzp (by rw [hzs]; exact h2') (by rw [hzt]; exact h2) c hk0
    rw [hzt, hzm] at this
    refine ⟨_, (hkk D σ h1 h2 _).mpr this, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, wordAction_mul_wordAction_inv, Matrix.one_mulVec]

lemma wordAction_diagonal_range_eq_weightAction_range (I : Ideal (FrameGroupoidRing k R r)) (f₀ : R) (ρs : Fin P → R) (e' : Fin r → ℕ) (hth : IsStableUnderWeightConjugation k R r e' I)
    {dl : ℕ} (Kb : Matrix (Fin (wordIndexCount r P d)) (Fin dl) R) (a₁ : R)
    (hkk : ∀ (D : Type u) [CommRing D] (σ : R →+* D), IsUnit (σ a₁) → IsUnit (σ f₀) → ∀ c,
      c ∈ LinearMap.range (Kb.map σ).mulVecLin ↔ IsKernelPoint I f₀ ρs σ c)
    {D : Type u} [CommRing D] (σ : R →+* D) (h1 : IsUnit (σ a₁)) (h2 : IsUnit (σ f₀)) (u : Dˣ) :
    (LinearMap.range (Kb.map σ).mulVecLin).map
        (wordAction (diagonal fun i => ((u⁻¹ : Dˣ) : D) ^ e' i) :
          Matrix (Fin (wordIndexCount r P d)) (Fin (wordIndexCount r P d)) D).mulVecLin =
      (LinearMap.range (Kb.map σ).mulVecLin).map
        (weightAction e' ((u⁻¹ : Dˣ) : D) : Matrix (Fin (wordIndexCount r P d)) (Fin (wordIndexCount r P d)) D).mulVecLin := by
  set V := LinearMap.range (Kb.map σ).mulVecLin with hV
  have hpres : ∀ w : Dˣ, ∀ c ∈ V, (weightedWordAction e' (diagonal fun i => ((w⁻¹ : Dˣ) : D) ^ e' i) (w : D) :
      Matrix (Fin (wordIndexCount r P d)) (Fin (wordIndexCount r P d)) D) *ᵥ c ∈ V := by
    intro w c hc
    exact (hkk D σ h1 h2 _).mpr (isKernelPoint_weightedWordAction_diagonal I f₀ ρs e' hth σ w c ((hkk D σ h1 h2 c).mp hc))
  set T : Matrix (Fin (wordIndexCount r P d)) (Fin (wordIndexCount r P d)) D :=
    weightedWordAction e' (diagonal fun i => ((u⁻¹ : Dˣ) : D) ^ e' i) (u : D) with hT
  set T' : Matrix (Fin (wordIndexCount r P d)) (Fin (wordIndexCount r P d)) D :=
    weightedWordAction e' (diagonal fun i => (((u⁻¹)⁻¹ : Dˣ) : D) ^ e' i) ((u⁻¹ : Dˣ) : D) with hT'
  have hTT' : T * T' = 1 := by
    rw [hT, hT', ← weightedWordAction_mul, Matrix.diagonal_mul_diagonal, inv_inv, Units.mul_inv]
    have : (fun i => ((u⁻¹ : Dˣ) : D) ^ e' i * (u : D) ^ e' i) = fun _ => (1 : D) := by
      funext i; rw [← mul_pow, Units.inv_mul, one_pow]
    rw [this, Matrix.diagonal_one, weightedWordAction_one]
  have hTV : V.map T.mulVecLin = V := by
    apply le_antisymm
    · rintro _ ⟨c, hc, rfl⟩
      exact hpres u c hc
    · intro c hc
      refine ⟨T' *ᵥ c, hpres u⁻¹ c hc, ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hTT', Matrix.one_mulVec]
  have hW : (wordAction (diagonal fun i => ((u⁻¹ : Dˣ) : D) ^ e' i) :
      Matrix (Fin (wordIndexCount r P d)) (Fin (wordIndexCount r P d)) D) = weightAction e' ((u⁻¹ : Dˣ) : D) * T := by
    rw [hT, weightedWordAction_eq, ← Matrix.mul_assoc, ← wordAction_weightAction_comm, Matrix.mul_assoc,
      ← weightAction_mul, Units.inv_mul, weightAction_one, Matrix.mul_one]
  rw [hW, Matrix.mulVecLin_mul, Submodule.map_comp, hTV]

end

end Desingularization.FunctorialResolution.OrbitSeparation
