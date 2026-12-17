import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.DiskNormContinuity
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.GeometricConnectedness
open Polynomial
open scoped TensorProduct

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DiskConnectedness

theorem eq_of_mul_eq {K : Type*} [Field K] [IsAlgClosed K] (F₁ F₂ : K[X] → ℝ)
    (h₁ : ∀ p q, F₁ (p * q) = F₁ p * F₁ q) (h₂ : ∀ p q, F₂ (p * q) = F₂ p * F₂ q)
    (hC : ∀ c, F₁ (C c) = F₂ (C c)) (hX : ∀ c, F₁ (X - C c) = F₂ (X - C c)) (P : K[X]) :
    F₁ P = F₂ P := by
  have hm : ∀ s : Multiset K,
      F₁ (s.map fun a => X - C a).prod = F₂ (s.map fun a => X - C a).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simpa using hC 1
    | cons a s ih => rw [Multiset.map_cons, Multiset.prod_cons, h₁, h₂, ih, hX]
  rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := P)),
    h₁, h₂, hC, hm]

section
variable {C N N' : Type u} [NormedField C] [NormedField N] [NormedField N'] [NormedAlgebra C N]
  [NormedAlgebra C N']

noncomputable def inclusion (a : N) : N'[X] →+* N ⊗[C] N' :=
  eval₂RingHom (Algebra.TensorProduct.includeRight : N' →ₐ[C] N ⊗[C] N').toRingHom (a ⊗ₜ 1)

theorem embedding_C (a : N) (b : N') : inclusion (C := C) a (Polynomial.C b) = (1 : N) ⊗ₜ b := by
  simp [inclusion]

theorem embedding_X (a : N) : inclusion (C := C) (N' := N') a X = a ⊗ₜ 1 := by simp [inclusion]

theorem embedding_map (a : N) (P : C[X]) :
    inclusion (C := C) (N' := N') a (P.map (algebraMap C N')) = (aeval a P) ⊗ₜ (1 : N') := by
  have h1 : inclusion (C := C) (N' := N') a (P.map (algebraMap C N')) = aeval (a ⊗ₜ[C] (1 : N')) P := by
    rw [inclusion, coe_eval₂RingHom, eval₂_map, aeval_def]
    congr 1
    ext c
    simp [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul]
  rw [h1]
  have := Polynomial.aeval_algHom_apply
    (Algebra.TensorProduct.includeLeft : N →ₐ[C] N ⊗[C] N') a P
  simpa using this

theorem embedding_X_sub (a : N) (c : C) :
    inclusion (C := C) (N' := N') a (X - Polynomial.C (algebraMap C N' c)) =
      (a - algebraMap C N c) ⊗ₜ (1 : N') := by
  have := embedding_map (C := C) (N' := N') a (X - Polynomial.C c)
  simpa using this

theorem isSeminorm_of_mem {x : N ⊗[C] N' → ℝ} (hx : x ∈ specPair C N N') : SeminormData x ∧ x 1 = 1 := by
  obtain ⟨hm, hna, ht⟩ := hx
  have h0 : x 0 = 0 := by
    have := ht 0 1; rw [TensorProduct.zero_tmul] at this; simpa using this
  have h1 : x 1 = 1 := by
    have := ht 1 1; rw [Algebra.TensorProduct.one_def] at *; simpa using this
  have hneg1 : x (-1) = 1 := by
    have := ht (-1) 1
    rw [TensorProduct.neg_tmul, ← Algebra.TensorProduct.one_def] at this; simpa using this
  have hneg : ∀ z, x (-z) = x z := fun z => by rw [neg_eq_neg_one_mul, hm, hneg1, one_mul]
  refine ⟨⟨h0, fun z => ?_, hm, hna, hneg⟩, h1⟩
  have := hna z (-z)
  rw [add_neg_cancel, h0, hneg, max_self] at this
  exact this

variable (a : N) {x : N ⊗[C] N' → ℝ}

theorem eval_embedding_C (hx : x ∈ specPair C N N') (b : N') : x (inclusion (C := C) a (Polynomial.C b)) = ‖b‖ := by
  rw [embedding_C, hx.2.2]; simp

theorem eval_embedding_X_sub (hx : x ∈ specPair C N N') (c : C) :
    x (inclusion (C := C) a (X - Polynomial.C (algebraMap C N' c))) = ‖a - algebraMap C N c‖ := by
  rw [embedding_X_sub, hx.2.2]; simp

theorem eval_embedding_map (hx : x ∈ specPair C N N') (P : C[X]) :
    x (inclusion (C := C) a (P.map (algebraMap C N'))) = ‖aeval a P‖ := by
  rw [embedding_map, hx.2.2]; simp

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DiskConnectedness
