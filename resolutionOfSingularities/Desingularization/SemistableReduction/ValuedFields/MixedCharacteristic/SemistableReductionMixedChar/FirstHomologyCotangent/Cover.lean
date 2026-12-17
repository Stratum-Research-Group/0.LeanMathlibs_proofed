import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.FirstHomologyCotangent.Representation
open Algebra MvPolynomial
open scoped TensorProduct
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.CohomologicalFlatness

theorem injective_of_cover (A B B' : Type u) [CommRing A] [CommRing B] [CommRing B'] [Algebra A B] [Algebra A B'] [Algebra B B']
    [IsScalarTower A B B']
    (h : ∀ S : Finset B', ∃ R : Subalgebra B B', (∀ a ∈ S, a ∈ R) ∧ Function.Injective (baseFirstCohomology A B R)) :
    Function.Injective (baseFirstCohomology A B B') := by
  classical
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨s, rfl⟩ := TensorProduct.exists_finset x
  have hrep : ∀ m : H1Cotangent A B, ∃ f : MvPolynomial B A, ∃ hf : f ∈ (Generators.self A B).toExtension.ker,
      m.1 = Extension.Cotangent.mk ⟨f, hf⟩ := fun m => by
    obtain ⟨⟨f, hf⟩, h⟩ := Extension.Cotangent.mk_surjective m.1
    exact ⟨f, hf, h.symm⟩
  choose F hF hm using hrep
  rw [firstHomologyCotangentBase_eq_zero_iff s Prod.fst Prod.snd (fun i => F i.2) (fun i => hF i.2) (fun i => hm i.2)] at hx
  obtain ⟨T, hT⟩ := sq_le_descent _ hx
  obtain ⟨R, hR, hinj⟩ := h (T ∪ s.image Prod.fst)
  let j : R →ₐ[A] B' := R.val.restrictScalars A
  have hj : Function.Injective j := Subtype.val_injective
  let o : B' × H1Cotangent A B → R := fun i => if hi : i.1 ∈ R then ⟨i.1, hi⟩ else 0
  have ho : ∀ i ∈ s, (o i : B') = i.1 := by
    intro i hi
    have : i.1 ∈ R := hR _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))
    simp only [o, dif_pos this]
  have h2 := hT R j hj (fun a ha => ⟨⟨a, hR a (Finset.mem_union_left _ ha)⟩, rfl⟩)
    (∑ i ∈ s, X (o i) * rename (algebraMap B R) (F i.2)) (by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [map_mul, rename_X, rename_rename]
      have h1 : j (o i) = i.1 := ho i hi
      have h2 : (j ∘ algebraMap B R : B → B') = algebraMap B B' := rfl
      rw [h1, h2])
  rw [← firstHomologyCotangentBase_eq_zero_iff s o Prod.snd (fun i => F i.2) (fun i => hF i.2) (fun i => hm i.2)] at h2
  have h3 := hinj (h2.trans (map_zero _).symm)
  have h4 := congrArg (LinearMap.rTensor (H1Cotangent A B) R.val.toLinearMap) h3
  rw [map_sum, map_zero] at h4
  rw [← h4]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [LinearMap.rTensor_tmul]
  congr 1
  exact (ho i hi).symm

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.CohomologicalFlatness
