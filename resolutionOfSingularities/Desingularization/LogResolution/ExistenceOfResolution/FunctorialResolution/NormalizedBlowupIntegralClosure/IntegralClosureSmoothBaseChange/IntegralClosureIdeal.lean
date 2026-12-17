import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.GradingMap
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.IntegralClosureIdeal
open Polynomial TensorProduct

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.integralClosureSet {A : Type*} [CommRing A] (I : Ideal A) : Set A :=
  {x | IsIntegral (reesAlgebra I) (monomial 1 x : A[X])}

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.reesTensorEquiv (I : Ideal A) :
    ((reesAlgebra I) ⊗[A] B) ⊗[reesAlgebra I] A[X] ≃+* B[X] :=
  ((Algebra.TensorProduct.comm (reesAlgebra I) ((reesAlgebra I) ⊗[A] B) A[X]).toRingEquiv.trans
    (Algebra.TensorProduct.cancelBaseChange A (reesAlgebra I) (reesAlgebra I) A[X] B).toRingEquiv).trans
  ((Algebra.TensorProduct.comm A A[X] B).toRingEquiv.trans (polyEquivTensor A B).symm.toRingEquiv)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.reesTensorEquiv_tmul (I : Ideal A) (r : reesAlgebra I) (b : B) (c : A[X]) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.reesTensorEquiv I ((r ⊗ₜ[A] b) ⊗ₜ[reesAlgebra I] c) = C b * ((r : A[X]) * c).map (algebraMap A B) := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.reesTensorEquiv, Algebra.TensorProduct.comm_tmul, polyEquivTensor_symm_apply_tmul_eq_smul,
    smul_eq_C_mul, Subalgebra.smul_def]

set_option maxHeartbeats 1000000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.reesTensorEquiv_coeff_one_mem (I : Ideal A)
    (w : ((reesAlgebra I) ⊗[A] B) ⊗[reesAlgebra I] integralClosure (reesAlgebra I) A[X]) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.reesTensorEquiv I ((TensorProduct.toIntegralClosure (reesAlgebra I) ((reesAlgebra I) ⊗[A] B) A[X] w :
      integralClosure _ _) : ((reesAlgebra I) ⊗[A] B) ⊗[reesAlgebra I] A[X])).coeff 1 ∈
      Ideal.span (algebraMap A B '' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.integralClosureSet I) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    let f := TensorProduct.toIntegralClosure (reesAlgebra I) ((reesAlgebra I) ⊗[A] B) A[X]
    have hadd : f (x + y) = f x + f y := f.toRingHom.map_add x y
    rw [hadd, Subalgebra.coe_add, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.reesTensorEquiv I).map_add, Polynomial.coeff_add]
    exact Ideal.add_mem _ hx hy
  | tmul x c =>
    have hc : IsIntegral (reesAlgebra I) (c : A[X]) := c.2
    simp only [TensorProduct.toIntegralClosure, AlgHom.coe_codRestrict,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Subalgebra.coe_val]
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      rw [add_tmul, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.reesTensorEquiv I).map_add, Polynomial.coeff_add]
      exact Ideal.add_mem _ hx hy
    | tmul r b =>
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.reesTensorEquiv_tmul, coeff_C_mul, coeff_map]
      refine Ideal.mul_mem_left _ b (Ideal.subset_span ⟨_, ?_, rfl⟩)
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.isIntegral_monomial_coeff I ((isIntegral_algebraMap (x := r)).mul hc) 1

set_option maxHeartbeats 1000000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.reesTensorEquiv_symm_mem_range (I : Ideal A) (p : reesAlgebra (I.map (algebraMap A B))) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.reesTensorEquiv I).symm (p : B[X]) ∈ (algebraMap ((reesAlgebra I) ⊗[A] B)
      (((reesAlgebra I) ⊗[A] B) ⊗[reesAlgebra I] A[X])).range := by
  have hC : ∀ b : B, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.reesTensorEquiv I).symm (C b) ∈ (algebraMap ((reesAlgebra I) ⊗[A] B)
      (((reesAlgebra I) ⊗[A] B) ⊗[reesAlgebra I] A[X])).range := by
    intro b
    refine ⟨1 ⊗ₜ b, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.reesTensorEquiv I).eq_symm_apply.mpr ?_⟩
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.reesTensorEquiv_tmul]
    simp
  have hM : ∀ a ∈ I, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.reesTensorEquiv I).symm (monomial 1 (algebraMap A B a)) ∈
      (algebraMap ((reesAlgebra I) ⊗[A] B) (((reesAlgebra I) ⊗[A] B) ⊗[reesAlgebra I] A[X])).range := by
    intro a ha
    have hm : monomial 1 a ∈ reesAlgebra I := reesAlgebra.monomial_mem.mpr (by rwa [pow_one])
    refine ⟨(⟨monomial 1 a, hm⟩ : reesAlgebra I) ⊗ₜ 1, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.reesTensorEquiv I).eq_symm_apply.mpr ?_⟩
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.reesTensorEquiv_tmul]
    simp [map_monomial]
  suffices H : ∀ q ∈ reesAlgebra (I.map (algebraMap A B)), (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.reesTensorEquiv I).symm q ∈
      (algebraMap ((reesAlgebra I) ⊗[A] B) (((reesAlgebra I) ⊗[A] B) ⊗[reesAlgebra I] A[X])).range from
    H _ p.2
  intro q hq
  rw [← adjoin_monomial_eq_reesAlgebra] at hq
  induction hq using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    have hj' : j ∈ Ideal.span (algebraMap A B '' I) := hj
    clear hj
    induction hj' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      exact hM a ha
    | zero =>
      rw [map_zero, map_zero]
      exact Subring.zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add, map_add]
      exact Subring.add_mem _ hx hy
    | smul b x _ hx =>
      rw [LinearMap.map_smul, smul_eq_C_mul, map_mul]
      exact Subring.mul_mem _ (hC b) hx
  | algebraMap b => exact hC b
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Subring.add_mem _ hx hy
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact Subring.mul_mem _ hx hy

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.integralClosureIdeal (J : Ideal B) : Ideal B where
  carrier := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.integralClosureSet J
  add_mem' {x y} hx hy := by
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.integralClosureSet, Set.mem_ofPred_eq] at *
    rw [map_add]
    exact hx.add hy
  zero_mem' := by
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.integralClosureSet, Set.mem_ofPred_eq, map_zero]
    exact isIntegral_zero
  smul_mem' b x hx := by
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.integralClosureSet, Set.mem_ofPred_eq] at *
    rw [smul_eq_mul, ← C_mul_monomial]
    have hb : C b ∈ reesAlgebra J := by
      rw [← monomial_zero_left]
      exact reesAlgebra.monomial_mem.mpr (by simp)
    exact (isIntegral_algebraMap (x := (⟨C b, hb⟩ : reesAlgebra J))).mul hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.algebraMap_mem_integralClosureSet_map (I : Ideal A) {x : A} (hx : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.integralClosureSet I) :
    algebraMap A B x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.integralClosureSet (I.map (algebraMap A B)) := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.integralClosureSet, Set.mem_ofPred_eq] at *
  have hc : ∀ r : reesAlgebra I, mapRingHom (algebraMap A B) (algebraMap (reesAlgebra I) A[X] r) ∈
      (algebraMap (reesAlgebra (I.map (algebraMap A B))) B[X]).range := by
    intro r
    have hr : (r : A[X]) ∈ reesAlgebra I := r.2
    rw [mem_reesAlgebra_iff] at hr
    have hm : (r : A[X]).map (algebraMap A B) ∈ reesAlgebra (I.map (algebraMap A B)) := by
      rw [mem_reesAlgebra_iff]
      intro i
      rw [coeff_map, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ (hr i)
    exact ⟨⟨_, hm⟩, rfl⟩
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.isIntegral_map_of_range (mapRingHom (algebraMap A B)) hc hx
  simpa [map_monomial] using this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.mem_span_of_mem_integralClosureSet_map [Algebra.Smooth A B] (I : Ideal A) {y : B}
    (hy : y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.integralClosureSet (I.map (algebraMap A B))) : y ∈ Ideal.span (algebraMap A B '' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.integralClosureSet I) := by
  have h1 : IsIntegral ((reesAlgebra I) ⊗[A] B) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.reesTensorEquiv I).symm (monomial 1 y)) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.isIntegral_map_of_range (R := reesAlgebra (I.map (algebraMap A B))) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.reesTensorEquiv I).symm.toRingHom
      (fun p => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.reesTensorEquiv_symm_mem_range I p) hy
  obtain ⟨w, hw⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth (R := reesAlgebra I)
    (S := (reesAlgebra I) ⊗[A] B) (B := A[X])).2 ⟨_, h1⟩
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.reesTensorEquiv_coeff_one_mem I w
  rw [hw] at this
  simpa using this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.span_integralClosureSet_map_eq [Algebra.Smooth A B] (I : Ideal A) :
    (Ideal.span (algebraMap A B '' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.integralClosureSet I) : Set B) = {x | x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.integralClosureSet (I.map (algebraMap A B))} := by
  ext y
  constructor
  · intro hy
    have : Ideal.span (algebraMap A B '' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.integralClosureSet I) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.integralClosureIdeal (I.map (algebraMap A B)) := by
      rw [Ideal.span_le]
      rintro _ ⟨x, hx, rfl⟩
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.algebraMap_mem_integralClosureSet_map I hx
    exact this hy
  · intro hy
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.mem_span_of_mem_integralClosureSet_map I hy

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.IntegralClosureIdeal
