import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.DifferentialsOfQuotient
open KaehlerDifferential TensorProduct

section

variable {Q A : Type*} [CommRing Q] [CommRing A] [Algebra Q A]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.differential_mem_span_of_span_quotient (J : Ideal A) {σ : Type*} [Fintype σ] (f : σ → A)
    (hC : Submodule.span (A ⧸ J) (Set.range fun i => D Q (A ⧸ J) (Ideal.Quotient.mk J (f i))) = ⊤)
    (a : A) : D Q A a ∈ Submodule.span A (Set.range fun i => D Q A (f i)) ⊔
      J • (⊤ : Submodule A Ω[A⁄Q]) ⊔ Submodule.span A (D Q A '' (J : Set A)) := by
  classical
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (A ⧸ J)).mp
    (show D Q (A ⧸ J) (Ideal.Quotient.mk J a) ∈ _ by rw [hC]; trivial)
  choose c' hc' using fun i => Ideal.Quotient.mk_surjective (c i)
  set ω := D Q A a - ∑ i, c' i • D Q A (f i) with hω
  have hker : mapBaseChange Q A (A ⧸ J) (1 ⊗ₜ ω) = 0 := by
    rw [mapBaseChange_tmul, one_smul, hω, map_sub, map_sum, map_D, sub_eq_zero,
      Ideal.Quotient.algebraMap_eq, ← hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.map_smul_of_tower, map_D, ← hc' i, Ideal.Quotient.algebraMap_eq,
      ← Ideal.Quotient.algebraMap_eq, algebraMap_smul]
  obtain ⟨t, ht⟩ := (exact_kerCotangentToTensor_mapBaseChange Q A (A ⧸ J)
    Ideal.Quotient.mk_surjective _).mp hker
  obtain ⟨⟨j, hj⟩, rfl⟩ := Ideal.toCotangent_surjective _ t
  rw [kerCotangentToTensor_toCotangent] at ht
  have hjJ : j ∈ J := by
    rw [RingHom.mem_ker, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem] at hj
    exact hj
  have hdiff : ω - D Q A j ∈ J • (⊤ : Submodule A Ω[A⁄Q]) := by
    rw [← Submodule.Quotient.mk_eq_zero, ← one_smul A (ω - D Q A j),
      ← TensorProduct.quotTensorEquivQuotSMul_mk_tmul, map_one, TensorProduct.tmul_sub,
      ← ht, sub_self, map_zero]
  have hsplit : D Q A a = ∑ i, c' i • D Q A (f i) + (ω - D Q A j) + D Q A j := by
    rw [hω]; abel
  rw [hsplit]
  refine Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.mem_sup_left (Submodule.mem_sup_left ?_))
    (Submodule.mem_sup_left (Submodule.mem_sup_right hdiff)))
    (Submodule.mem_sup_right (Submodule.subset_span ⟨j, hjJ, rfl⟩))
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.DifferentialsOfQuotient
