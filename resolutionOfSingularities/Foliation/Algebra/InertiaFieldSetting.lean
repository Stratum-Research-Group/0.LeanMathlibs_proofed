import Foliation.Algebra.InertiaFieldOfUnramified

universe u

namespace Foliation.Algebra

section

open Polynomial IntermediateField
open scoped Pointwise

variable {P F N : Type u} [CommRing P] [IsDomain P] [IsIntegrallyClosed P] [Field F] [Field N]
  [Algebra P F] [IsFractionRing P F] [Algebra F N] [Algebra P N] [IsScalarTower P F N]

@[instance_reducible]
noncomputable def galoisActionIntegralClosure : MulSemiringAction (N ≃ₐ[F] N) (integralClosure P N) where
  smul σ b := galoisRestrictIntegralClosure σ b
  one_smul _ := Subtype.ext rfl
  mul_smul _ _ _ := Subtype.ext rfl
  smul_zero σ := Subtype.ext (_root_.map_zero σ)
  smul_add σ _ _ := Subtype.ext (_root_.map_add σ _ _)
  smul_one σ := Subtype.ext (_root_.map_one σ)
  smul_mul σ _ _ := Subtype.ext (_root_.map_mul σ _ _)

attribute [local instance] galoisActionIntegralClosure

lemma galoisActionIntegralClosure_smul_val (σ : N ≃ₐ[F] N) (b : integralClosure P N) :
    ((σ • b : integralClosure P N) : N) = σ (b : N) := rfl

instance smulCommClass_galois_base_integralClosure : SMulCommClass (N ≃ₐ[F] N) P (integralClosure P N) :=
  ⟨fun σ a b => Subtype.ext (by
    rw [galoisActionIntegralClosure_smul_val, Subalgebra.coe_smul, Subalgebra.coe_smul, galoisActionIntegralClosure_smul_val, Algebra.smul_def,
      Algebra.smul_def, _root_.map_mul, IsScalarTower.algebraMap_apply P F N, AlgEquiv.commutes])⟩

variable (P) in

@[instance_reducible]
noncomputable def integralClosureAlgebraOverIntermediate (F' : IntermediateField F N) :
    Algebra (integralClosureIn P F') (integralClosure P N) :=
  (Subalgebra.inclusion (inf_le_left : integralClosureIn P F' ≤ integralClosure P N)).toRingHom.toAlgebra

lemma exists_notMem_prime_eq_multiset_prod (NN : Ideal (integralClosure P N)) [NN.IsPrime] (m : Multiset N)
    (hm : ∀ r ∈ m, ∃ z : integralClosure P N, z ∉ NN ∧ (z : N) = r) :
    ∃ z : integralClosure P N, z ∉ NN ∧ (z : N) = m.prod := by
  induction m using Multiset.induction_on with
  | empty =>
    refine ⟨1, ?_, by simp⟩
    exact (Ideal.ne_top_iff_one NN).1 (Ideal.IsPrime.ne_top inferInstance)
  | cons a m ih =>
    obtain ⟨z1, h1, e1⟩ := hm a (Multiset.mem_cons_self a m)
    obtain ⟨z2, h2, e2⟩ := ih (fun r hr => hm r (Multiset.mem_cons_of_mem hr))
    refine ⟨z1 * z2, Ideal.IsPrime.mul_notMem inferInstance h1 h2, ?_⟩
    rw [Multiset.prod_cons, ← e1, ← e2]
    rfl

section Fprime

variable [FiniteDimensional F N] [IsGalois F N]

attribute [local instance] integralClosureAlgebraOverIntermediate

lemma integralClosureAlgebraOverIntermediate_algebraMap_val (F' : IntermediateField F N) (x : integralClosureIn P F') :
    ((algebraMap (integralClosureIn P F') (integralClosure P N) x : integralClosure P N) : N) = x :=
  rfl

instance isScalarTower_base_intermediate_integralClosure (F' : IntermediateField F N) :
    IsScalarTower P (integralClosureIn P F') (integralClosure P N) :=
  IsScalarTower.of_algebraMap_eq (fun _ => Subtype.ext rfl)

instance smulCommClass_fixingSubgroup_integralClosure (F' : IntermediateField F N) :
    SMulCommClass F'.fixingSubgroup (integralClosureIn P F') (integralClosure P N) :=
  ⟨fun h b x => Subtype.ext (by
    rw [Subgroup.smul_def, Subgroup.smul_def, galoisActionIntegralClosure_smul_val, Algebra.smul_def, Algebra.smul_def,
      Subalgebra.coe_mul, Subalgebra.coe_mul, galoisActionIntegralClosure_smul_val, _root_.map_mul]
    congr 1
    exact (IntermediateField.mem_fixingSubgroup_iff F' h).1 h.2 _ (mem_integralClosureIn.1 b.2).2)⟩

instance isInvariant_fixingSubgroup_integralClosure (F' : IntermediateField F N) :
    Algebra.IsInvariant (integralClosureIn P F') (integralClosure P N) F'.fixingSubgroup :=
  ⟨fun b hb => by
    have hF : (b : N) ∈ F' := by
      rw [← IsGalois.fixedField_fixingSubgroup F', mem_fixedField_iff]
      intro σ hσ
      exact congrArg Subtype.val (hb ⟨σ, hσ⟩)
    exact ⟨⟨b, mem_integralClosureIn.2 ⟨(mem_integralClosure_iff P N).1 b.2, hF⟩⟩, Subtype.ext rfl⟩⟩

lemma exists_notMem_prime_eq_derivative_minpoly (NN : Ideal (integralClosure P N)) [NN.IsPrime] (θ : integralClosure P N)
    (hθ : ∀ σ : N ≃ₐ[F] N, σ • θ - θ ∈ NN → σ (θ : N) = θ) :
    ∃ z : integralClosure P N, z ∉ NN ∧
      (z : N) = aeval (θ : N) (derivative (minpoly F (θ : N))) := by
  classical
  set f := minpoly F (θ : N) with hf
  have hsplit : (f.map (algebraMap F N)).Splits := Normal.splits inferInstance (θ : N)
  have hsep : (f.map (algebraMap F N)).Separable :=
    (show (minpoly F (θ : N)).Separable from Algebra.IsSeparable.isSeparable F (θ : N)).map
  have hmonic : (f.map (algebraMap F N)).Monic :=
    (minpoly.monic (Algebra.IsIntegral.isIntegral (R := F) (θ : N))).map _
  have heq := hsplit.eq_prod_roots
  rw [hmonic.leadingCoeff, C_1, one_mul] at heq
  have hroot : (θ : N) ∈ (f.map (algebraMap F N)).roots := by
    rw [mem_roots hmonic.ne_zero, IsRoot, eval_map_algebraMap, hf, minpoly.aeval]
  have hval : aeval (θ : N) (derivative f) =
      (((f.map (algebraMap F N)).roots.erase (θ : N)).map (fun a => (θ : N) - a)).prod := by
    rw [← eval_multiset_prod_X_sub_C_derivative hroot, ← heq, derivative_map,
      eval_map_algebraMap]
  rw [hval]
  apply exists_notMem_prime_eq_multiset_prod NN
  intro r hr
  rw [Multiset.mem_map] at hr
  obtain ⟨a, ha, rfl⟩ := hr
  rw [Multiset.Nodup.mem_erase_iff (nodup_roots hsep)] at ha
  obtain ⟨hne, ha⟩ := ha
  have hev : aeval a f = 0 := by
    rw [mem_roots hmonic.ne_zero, IsRoot, eval_map_algebraMap] at ha
    exact ha
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root'
    (Algebra.IsAlgebraic.isAlgebraic (R := F) (θ : N)) hev
  refine ⟨θ - σ • θ, ?_, ?_⟩
  · intro hmem
    apply hne
    rw [← hσ]
    apply hθ σ
    have := NN.neg_mem_iff.2 hmem
    simpa using this
  · rw [Subalgebra.coe_sub, galoisActionIntegralClosure_smul_val, hσ]

lemma derivative_minpoly_mul_mem_algebraAdjoin (F' : IntermediateField F N) (θ : N) (hθF : θ ∈ F') (hθi : IsIntegral P θ)
    (hgen : IntermediateField.adjoin F {θ} = F') (y : N) (hyF : y ∈ F') (hyi : IsIntegral P y) :
    aeval θ (derivative (minpoly F θ)) * y ∈ Algebra.adjoin P {θ} := by
  set θ' : F' := ⟨θ, hθF⟩ with hθ'
  set y' : F' := ⟨y, hyF⟩ with hy'
  have : Algebra.IsSeparable F F' := Algebra.IsSeparable.of_algHom F N F'.val
  have hinj : Function.Injective ((F'.val).restrictScalars P) := Subtype.val_injective
  have hθ'i : IsIntegral P θ' := (isIntegral_algHom_iff _ hinj).1 hθi
  have hy'i : IsIntegral P y' := (isIntegral_algHom_iff _ hinj).1 hyi
  have hadj : Algebra.adjoin F {θ'} = ⊤ := by
    have h1 : (Algebra.adjoin F {θ'}).map F'.val = Algebra.adjoin F {θ} := by
      rw [AlgHom.map_adjoin_singleton]
      rfl
    have h2 : Algebra.adjoin F {θ} = F'.toSubalgebra := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic θ), hgen]
    rw [eq_top_iff]
    intro z _
    have hz : (z : N) ∈ (Algebra.adjoin F {θ'}).map F'.val := by
      rw [h1, h2]
      exact z.2
    obtain ⟨w, hw, hwz⟩ := Subalgebra.mem_map.1 hz
    have : w = z := Subtype.ext hwz
    rwa [← this]
  have hdual := traceForm_dualSubmodule_adjoin P F hadj hθ'i
  have hy : y' ∈ (Algebra.traceForm F F').dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin P {θ'})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro z hz
    rw [Algebra.traceForm_apply, Submodule.mem_one]
    have hzi : IsIntegral P z := adjoin_le_integralClosure hθ'i hz
    have := Algebra.isIntegral_trace (L := F) (F := F') (hy'i.mul hzi)
    exact IsIntegrallyClosed.isIntegral_iff.1 this
  rw [hdual] at hy
  obtain ⟨z, hz, hzy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hy
  set δ' := aeval θ' (derivative (minpoly F θ')) with hδ'
  have hδ'ne : δ' ≠ 0 :=
    (Algebra.IsSeparable.isSeparable F θ').aeval_derivative_ne_zero (minpoly.aeval F θ')
  have hz' : z = δ' * y' := by
    rw [← hzy, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hδ'ne, one_mul]
  have hmem : ((F'.val).restrictScalars P) (δ' * y') ∈
      (Algebra.adjoin P {θ'}).map ((F'.val).restrictScalars P) :=
    Subalgebra.mem_map.2 ⟨_, hz' ▸ hz, rfl⟩
  rw [AlgHom.map_adjoin_singleton] at hmem
  have hmin : minpoly F θ = minpoly F θ' := minpoly.algHom_eq F'.val Subtype.val_injective θ'
  have hδval : (δ' : N) = aeval θ (derivative (minpoly F θ)) := by
    rw [hmin]
    exact (aeval_algHom_apply F'.val θ' (derivative (minpoly F θ'))).symm
  rw [← hδval]
  exact hmem

end Fprime

end

end Foliation.Algebra
