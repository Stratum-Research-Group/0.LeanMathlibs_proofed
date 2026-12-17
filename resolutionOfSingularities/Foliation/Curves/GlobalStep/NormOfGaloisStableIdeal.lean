import Foliation.Curves.GlobalStep.IntegralClosureInExtension

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Polynomial

universe u

theorem prod_mem_submodule_pow_card {R A ι : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] (M : Submodule R A)
    (s : Finset ι) (f : ι → A) (h : ∀ i ∈ s, f i ∈ M) : ∏ i ∈ s, f i ∈ M ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ⟨1, _root_.map_one _⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact Submodule.mul_mem_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

theorem algEquiv_apply_mem_of_coe_eq_integralClosureInField' {A : Subalgebra k K} {At : Subalgebra k L} (hAt : (At : Set L) = integralClosureInField A) (σ : L ≃ₐ[K] L) {x : L}
    (hx : x ∈ At) : σ x ∈ At := by
  rw [← SetLike.mem_coe, hAt] at hx ⊢; exact algEquiv_apply_mem_integralClosureInField'' A σ hx

theorem algEquiv_apply_mem_span_of_galoisStable {A : Subalgebra k K} {At : Subalgebra k L} (hAt : (At : Set L) = integralClosureInField A) {G : Set L}
    (hG : ∀ σ : L ≃ₐ[K] L, ∀ x ∈ G, σ x ∈ G) (σ : L ≃ₐ[K] L) {x : L}
    (hx : x ∈ Submodule.span At G) : σ x ∈ Submodule.span At G := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span (hG σ y hy)
  | zero => rw [_root_.map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [_root_.map_add]; exact add_mem hy hz
  | smul a y _ hy =>
    rw [Subalgebra.smul_def, smul_eq_mul, _root_.map_mul]
    have : σ (a : L) * σ y = (⟨σ a, algEquiv_apply_mem_of_coe_eq_integralClosureInField' hAt σ a.2⟩ : At) • σ y := by rw [Subalgebra.smul_def, smul_eq_mul]
    rw [this]; exact Submodule.smul_mem _ _ hy

variable [FiniteDimensional K L] [IsGalois K L]

theorem algebraMap_norm_mem_span_pow_card {A : Subalgebra k K} {At : Subalgebra k L} (hAt : (At : Set L) = integralClosureInField A) {G : Set L}
    (hG : ∀ σ : L ≃ₐ[K] L, ∀ x ∈ G, σ x ∈ G) {x : L} (hx : x ∈ Submodule.span At G) :
    algebraMap K L (Algebra.norm K x) ∈ Submodule.span At G ^ Fintype.card (L ≃ₐ[K] L) := by
  rw [Algebra.norm_eq_prod_automorphisms, ← Finset.card_univ]
  exact prod_mem_submodule_pow_card _ _ _ fun σ _ => algEquiv_apply_mem_span_of_galoisStable hAt hG σ hx

theorem norm_mem_of_coe_eq_integralClosureInField {A : Subalgebra k K} (hA : IsAffineChart A) {At : Subalgebra k L} (hAt : (At : Set L) = integralClosureInField A)
    {x : L} (hx : x ∈ At) : Algebra.norm K x ∈ A := by
  apply mem_of_algebraMap_mem_integralClosureInField_of_isChart (L := L) hA
  rw [Algebra.norm_eq_prod_automorphisms, ← hAt]
  exact Subalgebra.prod_mem _ fun σ _ => algEquiv_apply_mem_of_coe_eq_integralClosureInField' hAt σ hx

end Foliation.Curves.GlobalStep
