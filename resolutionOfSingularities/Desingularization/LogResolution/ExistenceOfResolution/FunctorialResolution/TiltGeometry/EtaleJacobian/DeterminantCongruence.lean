import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.PolynomialPresentation
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.DeterminantCongruence
open MvPolynomial Matrix

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.det_smul_mem_span {L Ω σ : Type*} [CommRing L] [AddCommGroup Ω] [Module L Ω] [Fintype σ] [DecidableEq σ]
    (e v : σ → Ω) (M : Matrix σ σ L) (hv : ∀ j, v j = ∑ i, M i j • e i) (i : σ) :
    M.det • e i ∈ Submodule.span L (Set.range v) := by
  have key : M.det • e i = ∑ j, M.adjugate j i • v j := by
    simp_rw [hv, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have h : ∀ i', ∑ j, (M.adjugate j i * M i' j) • e i' = (M * M.adjugate) i' i • e i' := by
      intro i'
      rw [← Finset.sum_smul, Matrix.mul_apply]
      congr 1
      exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
    simp_rw [h, Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      ite_smul, zero_smul]
    rw [Finset.sum_ite_eq' Finset.univ i]
    simp
  rw [key]
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.det_sub_one_mem_of_block {L : Type*} [CommRing L] {a b : ℕ} (M : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) L) (I : Ideal L)
    (h11 : ∀ l l', M (Sum.inl l) (Sum.inl l') - (if l = l' then 1 else 0) ∈ I)
    (h21 : ∀ k l, M (Sum.inr k) (Sum.inl l) ∈ I)
    (h22 : ∀ k k', M (Sum.inr k) (Sum.inr k') - (if k = k' then 1 else 0) ∈ I) :
    M.det - 1 ∈ I := by
  rw [← Ideal.Quotient.eq, map_one, RingHom.map_det]
  have hM : (Ideal.Quotient.mk I).mapMatrix M =
      Matrix.fromBlocks 1 (fun l k => Ideal.Quotient.mk I (M (Sum.inl l) (Sum.inr k))) 0 1 := by
    ext i j
    rcases i with l | k <;> rcases j with l' | k'
    · have := Ideal.Quotient.eq.2 (h11 l l')
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl]
      rw [this, Matrix.one_apply]
      split_ifs <;> simp
    · simp [Matrix.fromBlocks]
    · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl,
        Sum.elim_inr, Matrix.zero_apply]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (h21 k l')
    · have := Ideal.Quotient.eq.2 (h22 k k')
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inr]
      rw [this, Matrix.one_apply]
      split_ifs <;> simp
  rw [hM]
  exact (Matrix.det_fromBlocks_zero₂₁ _ _ _).trans (by simp)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.DeterminantCongruence
