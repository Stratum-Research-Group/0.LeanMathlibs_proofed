import Desingularization.FunctorialResolution.IntegralClosureSmoothBaseChange.MonomialCoefficients
open Polynomial TensorProduct

namespace Desingularization.FunctorialResolution.IntegralClosureSmoothBaseChange

def integralClosureSet {A : Type*} [CommRing A] (I : Ideal A) : Set A :=
  {x | IsIntegral (reesAlgebra I) (monomial 1 x : A[X])}

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

noncomputable def reesTensorEquiv (I : Ideal A) :
    ((reesAlgebra I) ⊗[A] B) ⊗[reesAlgebra I] A[X] ≃+* B[X] :=
  ((Algebra.TensorProduct.comm (reesAlgebra I) ((reesAlgebra I) ⊗[A] B) A[X]).toRingEquiv.trans
    (Algebra.TensorProduct.cancelBaseChange A (reesAlgebra I) (reesAlgebra I) A[X] B).toRingEquiv).trans
  ((Algebra.TensorProduct.comm A A[X] B).toRingEquiv.trans (polyEquivTensor A B).symm.toRingEquiv)

theorem reesTensorEquiv_tmul (I : Ideal A) (r : reesAlgebra I) (b : B) (c : A[X]) :
    reesTensorEquiv I ((r ⊗ₜ[A] b) ⊗ₜ[reesAlgebra I] c) = C b * ((r : A[X]) * c).map (algebraMap A B) := by
  simp only [reesTensorEquiv, RingEquiv.trans_apply,
    AlgEquiv.coe_ringEquiv, Algebra.TensorProduct.comm_tmul,
    Algebra.TensorProduct.cancelBaseChange_tmul, polyEquivTensor_symm_apply_tmul_eq_smul,
    Polynomial.smul_eq_C_mul, Subalgebra.smul_def, smul_eq_mul]

theorem coeff_one_mem (I : Ideal A)
    (w : ((reesAlgebra I) ⊗[A] B) ⊗[reesAlgebra I] integralClosure (reesAlgebra I) A[X]) :
    (reesTensorEquiv I ((TensorProduct.toIntegralClosure (reesAlgebra I) ((reesAlgebra I) ⊗[A] B) A[X] w :
      integralClosure _ _) : ((reesAlgebra I) ⊗[A] B) ⊗[reesAlgebra I] A[X])).coeff 1 ∈
      Ideal.span (algebraMap A B '' integralClosureSet I) := by
  induction w with
  | add w₁ w₂ h₁ h₂ =>
    let φ := TensorProduct.toIntegralClosure (reesAlgebra I) ((reesAlgebra I) ⊗[A] B) A[X]
    have hadd : φ (w₁ + w₂) = φ w₁ + φ w₂ := φ.toRingHom.map_add w₁ w₂
    rw [hadd, Subalgebra.coe_add, RingEquiv.map_add, Polynomial.coeff_add]
    exact add_mem h₁ h₂
  | tmul s c =>
    have hc : ∀ r : reesAlgebra I, ((r : A[X]) * (c : A[X])).coeff 1 ∈ integralClosureSet I := by
      intro r
      have hi : IsIntegral (reesAlgebra I) ((r : A[X]) * (c : A[X])) :=
        (isIntegral_algebraMap (x := r)).mul c.2
      exact monomial_coeff_isIntegral I hi 1
    change (reesTensorEquiv I (s ⊗ₜ[reesAlgebra I] (c : A[X]))).coeff 1 ∈ _
    induction s with
    | add s₁ s₂ h₁ h₂ =>
      rw [TensorProduct.add_tmul, RingEquiv.map_add, Polynomial.coeff_add]
      exact add_mem h₁ h₂
    | tmul r b =>
      rw [reesTensorEquiv_tmul, coeff_C_mul, coeff_map]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, hc r, rfl⟩)

set_option maxHeartbeats 1000000 in
theorem reesTensorEquiv_symm_mem_range (I : Ideal A) (p : reesAlgebra (I.map (algebraMap A B))) :
    (reesTensorEquiv I).symm (p : B[X]) ∈ (algebraMap ((reesAlgebra I) ⊗[A] B)
      (((reesAlgebra I) ⊗[A] B) ⊗[reesAlgebra I] A[X])).range := by
  let K : Subring B[X] := ((algebraMap ((reesAlgebra I) ⊗[A] B)
      (((reesAlgebra I) ⊗[A] B) ⊗[reesAlgebra I] A[X])).range).comap
      (reesTensorEquiv I).symm.toRingHom
  have hC : ∀ b : B, C b ∈ K := by
    intro b
    refine ⟨(1 : reesAlgebra I) ⊗ₜ[A] b, ?_⟩
    rw [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.eq_symm_apply]
    change reesTensorEquiv I (((1 : reesAlgebra I) ⊗ₜ[A] b) ⊗ₜ[reesAlgebra I] (1 : A[X])) = C b
    rw [reesTensorEquiv_tmul]
    simp
  have hM : ∀ (i : ℕ) (a : A), a ∈ I ^ i → monomial i (algebraMap A B a) ∈ K := by
    intro i a ha
    refine ⟨(⟨monomial i a, reesAlgebra.monomial_mem.mpr ha⟩ : reesAlgebra I) ⊗ₜ[A] (1 : B), ?_⟩
    rw [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.eq_symm_apply]
    change reesTensorEquiv I (((⟨monomial i a, reesAlgebra.monomial_mem.mpr ha⟩ : reesAlgebra I) ⊗ₜ[A]
      (1 : B)) ⊗ₜ[reesAlgebra I] (1 : A[X])) = _
    rw [reesTensorEquiv_tmul]
    simp
  have hcoeff : ∀ (i : ℕ) (c : B), c ∈ (I.map (algebraMap A B)) ^ i → monomial i c ∈ K := by
    intro i c hc
    rw [← Ideal.map_pow] at hc
    induction hc using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨a, ha, rfl⟩ := hc
      exact hM i a ha
    | zero => simp [K.zero_mem]
    | add c d _ _ hc hd =>
      rw [map_add]
      exact K.add_mem hc hd
    | smul b c _ hc =>
      rw [smul_eq_mul, ← C_mul_monomial]
      exact K.mul_mem (hC b) hc
  show (p : B[X]) ∈ K
  have hp := p.2
  rw [mem_reesAlgebra_iff] at hp
  rw [(p : B[X]).as_sum_support]
  exact K.sum_mem fun i _ => hcoeff i _ (hp i)

def integralClosureIdeal (J : Ideal B) : Ideal B where
  carrier := integralClosureSet J
  add_mem' {x y} hx hy := by
    simp only [integralClosureSet, Set.mem_ofPred_eq] at *
    rw [map_add]
    exact hx.add hy
  zero_mem' := by
    simp only [integralClosureSet, Set.mem_ofPred_eq, map_zero]
    exact isIntegral_zero
  smul_mem' b x hx := by
    simp only [integralClosureSet, Set.mem_ofPred_eq] at *
    rw [smul_eq_mul, ← C_mul_monomial]
    have hb : C b ∈ reesAlgebra J := by
      rw [← monomial_zero_left]
      exact reesAlgebra.monomial_mem.mpr (by simp)
    exact (isIntegral_algebraMap (x := (⟨C b, hb⟩ : reesAlgebra J))).mul hx

theorem algebraMap_mem_integralClosureSet (I : Ideal A) {x : A} (hx : x ∈ integralClosureSet I) :
    algebraMap A B x ∈ integralClosureSet (I.map (algebraMap A B)) := by
  have hr : ∀ r : reesAlgebra I, (Polynomial.mapRingHom (algebraMap A B))
      (algebraMap (reesAlgebra I) A[X] r) ∈
      (algebraMap (reesAlgebra (I.map (algebraMap A B))) B[X]).range := by
    intro r
    have h2 := r.2
    rw [mem_reesAlgebra_iff] at h2
    refine ⟨⟨(r : A[X]).map (algebraMap A B), ?_⟩, rfl⟩
    rw [mem_reesAlgebra_iff]
    intro i
    rw [coeff_map, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ (h2 i)
  have h := isIntegral_of_map_mem_range (Polynomial.mapRingHom (algebraMap A B)) hr
    (show IsIntegral (reesAlgebra I) (monomial 1 x : A[X]) from hx)
  show IsIntegral (reesAlgebra (I.map (algebraMap A B))) (monomial 1 (algebraMap A B x) : B[X])
  simpa [Polynomial.map_monomial] using h

theorem mem_span_of_mem_integralClosureSet [Algebra.Smooth A B] (I : Ideal A) {y : B}
    (hy : y ∈ integralClosureSet (I.map (algebraMap A B))) : y ∈ Ideal.span (algebraMap A B '' integralClosureSet I) := by
  have hq : IsIntegral ((reesAlgebra I) ⊗[A] B) ((reesTensorEquiv I).symm (monomial 1 y)) :=
    isIntegral_of_map_mem_range (R := reesAlgebra (I.map (algebraMap A B)))
      (reesTensorEquiv I).symm.toRingHom (fun p => reesTensorEquiv_symm_mem_range I p)
      (show IsIntegral _ (monomial 1 y : B[X]) from hy)
  obtain ⟨w, hw⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth (R := reesAlgebra I)
    (S := (reesAlgebra I) ⊗[A] B) (B := A[X])).2 ⟨_, hq⟩
  have h := coeff_one_mem (B := B) I w
  rw [hw] at h
  simpa using h

theorem span_map_integralClosureSet_eq [Algebra.Smooth A B] (I : Ideal A) :
    (Ideal.span (algebraMap A B '' integralClosureSet I) : Set B) = {x | x ∈ integralClosureSet (I.map (algebraMap A B))} := by
  ext y
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
  constructor
  · intro h
    have hle : Ideal.span (algebraMap A B '' integralClosureSet I) ≤
        integralClosureIdeal (I.map (algebraMap A B)) := by
      rw [Ideal.span_le]
      rintro _ ⟨x, hx, rfl⟩
      exact algebraMap_mem_integralClosureSet I hx
    exact hle h
  · exact mem_span_of_mem_integralClosureSet I

end Desingularization.FunctorialResolution.IntegralClosureSmoothBaseChange
