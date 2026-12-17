import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.FirstHomologyCotangent.SquareIdeal
open Algebra MvPolynomial
open scoped TensorProduct
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.CohomologicalFlatness

variable {A B T : Type u} [CommRing A] [CommRing B] [CommRing T] [Algebra A B] [Algebra A T] [Algebra B T]
  [IsScalarTower A B T]

theorem rename_mem_ker (f : MvPolynomial B A) (hf : f ∈ (Generators.self A B).toExtension.ker) :
    rename (algebraMap B T) f ∈ (Generators.self A T).toExtension.ker := by
  change algebraMap (Generators.self A T).Ring T _ = 0
  have h0 : aeval (Generators.self A B).val f = 0 := by rw [← Generators.algebraMap_apply]; exact hf
  have := aeval_rename (IsScalarTower.toAlgHom A B T) f
  rw [h0, map_zero] at this
  rw [Generators.algebraMap_apply]
  exact this.symm

theorem term_mem_ker (o : T) (f : MvPolynomial B A) (hf : f ∈ (Generators.self A B).toExtension.ker) :
    (X o * rename (algebraMap B T) f : MvPolynomial T A) ∈ (Generators.self A T).toExtension.ker :=
  Ideal.mul_mem_left _ _ (rename_mem_ker f hf)

theorem defaultHom_eq_rename (f : MvPolynomial B A) :
    ((Generators.self A B).defaultHom (Generators.self A T)).toExtensionHom.toAlgHom f = rename (algebraMap B T) f := by
  have : ((Generators.self A B).defaultHom (Generators.self A T)).toAlgHom
      = (rename (algebraMap B T) : MvPolynomial B A →ₐ[A] MvPolynomial T A) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [rename_X]
    exact (Generators.Hom.toAlgHom_X _ _).trans rfl
  exact DFunLike.congr_fun this f

theorem term_eq (o : T) (m : H1Cotangent A B) (f : MvPolynomial B A) (hf : f ∈ (Generators.self A B).toExtension.ker)
    (hm : m.1 = Extension.Cotangent.mk ⟨f, hf⟩) :
    Extension.h1Cotangentι (o • H1Cotangent.map A A B T m) =
      Extension.Cotangent.mk ⟨(X o * rename (algebraMap B T) f : MvPolynomial T A), term_mem_ker o f hf⟩ := by
  obtain ⟨Xo, hXo, hXo'⟩ : ∃ Xo : (Generators.self A T).toExtension.Ring,
      algebraMap (Generators.self A T).toExtension.Ring T Xo = o ∧ Xo = (X o : MvPolynomial T A) := by
    refine ⟨(X o : MvPolynomial T A), ?_, rfl⟩
    change algebraMap (Generators.self A T).Ring T _ = o
    rw [Generators.algebraMap_apply, aeval_X]; rfl
  rw [map_smul]
  change o • Extension.Cotangent.map _ m.1 = _
  rw [hm, Extension.Cotangent.map_mk]
  conv_lhs => rw [← hXo]
  rw [algebraMap_smul, ← map_smul]
  congr 1
  apply Subtype.ext
  change Xo * _ = _
  rw [hXo']
  exact congrArg (fun t => (X o : MvPolynomial T A) * t) (defaultHom_eq_rename f)

theorem firstHomologyCotangentBase_eq_zero_iff {ι : Type*} (s : Finset ι) (o : ι → T) (m : ι → H1Cotangent A B) (f : ι → MvPolynomial B A)
    (hf : ∀ i, f i ∈ (Generators.self A B).toExtension.ker) (hm : ∀ i, (m i).1 = Extension.Cotangent.mk ⟨f i, hf i⟩) :
    baseFirstCohomology A B T (∑ i ∈ s, o i ⊗ₜ m i) = 0 ↔
      (∑ i ∈ s, X (o i) * rename (algebraMap B T) (f i) : MvPolynomial T A) ∈ (Generators.self A T).toExtension.ker ^ 2 := by
  have h1 : Extension.h1Cotangentι (baseFirstCohomology A B T (∑ i ∈ s, o i ⊗ₜ m i)) = Extension.Cotangent.mk
      (∑ i ∈ s, ⟨(X (o i) * rename (algebraMap B T) (f i) : MvPolynomial T A), term_mem_ker (o i) (f i) (hf i)⟩) := by
    rw [map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => term_eq (o i) (m i) (f i) (hf i) (hm i)
  rw [← map_eq_zero_iff _ Extension.h1Cotangentι_injective, h1, Extension.Cotangent.mk_eq_zero_iff,
    AddSubmonoidClass.coe_finsetSum]
  rfl

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.CohomologicalFlatness
