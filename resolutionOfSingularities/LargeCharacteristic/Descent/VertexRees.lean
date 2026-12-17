import LargeCharacteristic.Descent.VertexParts
import LargeCharacteristic.GenericRank
import LargeCharacteristic.Foundations.CompleteLocal

noncomputable section

namespace LargeCharacteristic

namespace Descent

open IsLocalRing
open scoped TensorProduct

section E

variable {O : Type*} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] {m e f : ℕ}
  (x : Fin m → O) (Y : Fin e → O) (u : Fin f → O) (N : ℕ) (n : Fin e → ℕ)

abbrev vertexAlgebraE : Subalgebra (Completion O) (Laurent (Completion O) 1) :=
  vertexAlgebra (fun i => algebraMap O (Completion O) (x i))
    (fun j => algebraMap O (Completion O) (Y j)) N n

def vertexIdealO : Ideal (vertexAlgebra x Y N n) :=
  Ideal.span (Set.range (fun i => algebraMap O (vertexAlgebra x Y N n) (u i)) ∪
    {vertexT x Y N n} ∪ Set.range (vertexX x Y N n) ∪ Set.range (vertexY x Y N n))

def vertexIdealE : Ideal (vertexAlgebraE x Y N n) :=
  Ideal.span (Set.range (fun i => algebraMap (Completion O) (vertexAlgebraE x Y N n)
      (algebraMap O (Completion O) (u i))) ∪
    {vertexT _ _ N n} ∪ Set.range (vertexX _ _ N n) ∪ Set.range (vertexY _ _ N n))

theorem vertexToE_mem (z : vertexAlgebra x Y N n) :
    AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (algebraMap O (Completion O)) (z : Laurent O 1) ∈
      vertexAlgebraE x Y N n := by
  obtain ⟨z, hz⟩ := z
  induction hz using Algebra.adjoin_induction with
  | mem g hg =>
    apply Algebra.subset_adjoin
    rcases hg with (hg | ⟨i, rfl⟩) | ⟨j, rfl⟩
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      left; left
      simp [Laurent.tau, Laurent.monomial]
    · left; right
      exact ⟨i, by simp [Laurent.monomial]⟩
    · right
      exact ⟨j, by simp [Laurent.monomial]⟩
  | algebraMap r =>
    have : AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (algebraMap O (Completion O))
        (algebraMap O (Laurent O 1) r) =
        algebraMap (Completion O) (Laurent (Completion O) 1) (algebraMap O (Completion O) r) := by
      simp [AddMonoidAlgebra.coe_algebraMap]
    rw [this]
    exact Subalgebra.algebraMap_mem _ _
  | add a b _ _ ha hb =>
    rw [map_add]
    exact add_mem ha hb
  | mul a b _ _ ha hb =>
    rw [map_mul]
    exact mul_mem ha hb

def vertexToE : vertexAlgebra x Y N n →+* vertexAlgebraE x Y N n :=
  ((AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (algebraMap O (Completion O))).comp
    (vertexAlgebra x Y N n).val.toRingHom).codRestrict (vertexAlgebraE x Y N n)
      fun z => vertexToE_mem x Y N n z

theorem vertexToE_apply (z : vertexAlgebra x Y N n) :
    ((vertexToE x Y N n z : vertexAlgebraE x Y N n) : Laurent (Completion O) 1) =
      AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (algebraMap O (Completion O)) (z : Laurent O 1) :=
  rfl

section Descend

private theorem vertexRees_map_vertexIdeal :
    (vertexIdealO x Y u N n).map (vertexToE x Y N n) = vertexIdealE x Y u N n := by
  have h1 : (vertexToE x Y N n) ∘ (fun i => algebraMap O (vertexAlgebra x Y N n) (u i)) =
      fun i => algebraMap (Completion O) (vertexAlgebraE x Y N n)
        (algebraMap O (Completion O) (u i)) := by
    funext i
    apply Subtype.ext
    simp [vertexToE_apply, AddMonoidAlgebra.coe_algebraMap]
  have h2 : (vertexToE x Y N n) ∘ (vertexX x Y N n) = vertexX _ _ N n := by
    funext i
    apply Subtype.ext
    simp [vertexToE_apply, vertexX, Laurent.monomial]
  have h3 : (vertexToE x Y N n) ∘ (vertexY x Y N n) = vertexY _ _ N n := by
    funext j
    apply Subtype.ext
    simp [vertexToE_apply, vertexY, Laurent.monomial]
  have h4 : vertexToE x Y N n (vertexT x Y N n) = vertexT _ _ N n := by
    apply Subtype.ext
    simp [vertexToE_apply, vertexT, Laurent.tau, Laurent.monomial]
  rw [vertexIdealO, vertexIdealE, Ideal.map_span, Set.image_union, Set.image_union,
    Set.image_union, ← Set.range_comp, ← Set.range_comp, ← Set.range_comp, Set.image_singleton,
    h1, h2, h3, h4]

private def vertexRees_tensorMap :
    Completion O ⊗[O] vertexAlgebra x Y N n →ₐ[O] Laurent (Completion O) 1 :=
  ((AddMonoidAlgebra.scalarTensorEquiv O (Completion O) (M := Fin 1 → ℤ)).toAlgHom.restrictScalars O).comp
    (Algebra.TensorProduct.map (AlgHom.id O (Completion O)) (vertexAlgebra x Y N n).val)

private theorem vertexRees_tensorMap_tmul (d : Completion O) (a : vertexAlgebra x Y N n) :
    vertexRees_tensorMap x Y N n (d ⊗ₜ a) =
      d • ((vertexToE x Y N n a : vertexAlgebraE x Y N n) : Laurent (Completion O) 1) := by
  rw [vertexToE_apply]
  simp only [vertexRees_tensorMap, AlgHom.coe_comp, Function.comp_apply,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.coe_restrictScalars']
  exact (AddMonoidAlgebra.scalarTensorEquiv_tmul (R := O) (A := Completion O) (M := Fin 1 → ℤ) d
    ((vertexAlgebra x Y N n).val a)).trans rfl

private theorem vertexRees_tensorMap_injective :
    Function.Injective (vertexRees_tensorMap x Y N n) := by
  have hlin : (Algebra.TensorProduct.map (AlgHom.id O (Completion O))
      (vertexAlgebra x Y N n).val).toLinearMap =
      LinearMap.lTensor (Completion O) (vertexAlgebra x Y N n).val.toLinearMap :=
    TensorProduct.ext' fun _ _ => rfl
  have h1 : Function.Injective (Algebra.TensorProduct.map (AlgHom.id O (Completion O))
      (vertexAlgebra x Y N n).val) := by
    have h := Module.Flat.lTensor_preserves_injective_linearMap (M := Completion O)
      (vertexAlgebra x Y N n).val.toLinearMap Subtype.val_injective
    rw [← hlin] at h
    exact h
  exact (AddMonoidAlgebra.scalarTensorEquiv O (Completion O) (M := Fin 1 → ℤ)).injective.comp h1

private theorem vertexRees_tensorMap_mem (t : Completion O ⊗[O] vertexAlgebra x Y N n) :
    vertexRees_tensorMap x Y N n t ∈ vertexAlgebraE x Y N n := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Subalgebra.zero_mem _
  | tmul d a =>
    rw [vertexRees_tensorMap_tmul]
    exact Subalgebra.smul_mem _ (vertexToE x Y N n a).2 d
  | add t s ht hs => rw [map_add]; exact Subalgebra.add_mem _ ht hs

private def vertexRees_toE :
    Completion O ⊗[O] vertexAlgebra x Y N n →+* vertexAlgebraE x Y N n :=
  (vertexRees_tensorMap x Y N n).toRingHom.codRestrict (vertexAlgebraE x Y N n)
    (vertexRees_tensorMap_mem x Y N n)

private theorem vertexRees_toE_coe (t : Completion O ⊗[O] vertexAlgebra x Y N n) :
    ((vertexRees_toE x Y N n t : vertexAlgebraE x Y N n) : Laurent (Completion O) 1) =
      vertexRees_tensorMap x Y N n t := rfl

private theorem vertexRees_toE_surjective : Function.Surjective (vertexRees_toE x Y N n) := by
  rintro ⟨e, he⟩
  suffices H : ∃ t, vertexRees_tensorMap x Y N n t = e by
    obtain ⟨t, ht⟩ := H
    exact ⟨t, Subtype.ext ht⟩
  induction he using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with (hg | ⟨i, rfl⟩) | ⟨j, rfl⟩
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      refine ⟨1 ⊗ₜ vertexT x Y N n, ?_⟩
      rw [vertexRees_tensorMap_tmul, one_smul, vertexToE_apply]
      simp [vertexT, Laurent.tau, Laurent.monomial]
    · refine ⟨1 ⊗ₜ vertexX x Y N n i, ?_⟩
      rw [vertexRees_tensorMap_tmul, one_smul, vertexToE_apply]
      simp [vertexX, Laurent.monomial]
    · refine ⟨1 ⊗ₜ vertexY x Y N n j, ?_⟩
      rw [vertexRees_tensorMap_tmul, one_smul, vertexToE_apply]
      simp [vertexY, Laurent.monomial]
  | algebraMap d =>
    refine ⟨d ⊗ₜ 1, ?_⟩
    rw [vertexRees_tensorMap_tmul, map_one, Subalgebra.coe_one, Algebra.algebraMap_eq_smul_one]
  | add a b _ _ ha hb =>
    obtain ⟨t, ht⟩ := ha
    obtain ⟨s, hs⟩ := hb
    exact ⟨t + s, by rw [map_add, ht, hs]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨t, ht⟩ := ha
    obtain ⟨s, hs⟩ := hb
    exact ⟨t * s, by rw [map_mul, ht, hs]⟩

private theorem vertexRees_toE_comp_includeRight :
    (vertexRees_toE x Y N n).comp
      (Algebra.TensorProduct.includeRight : vertexAlgebra x Y N n →ₐ[O]
        Completion O ⊗[O] vertexAlgebra x Y N n).toRingHom = vertexToE x Y N n := by
  ext a
  rw [RingHom.comp_apply, vertexRees_toE_coe]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
  rw [vertexRees_tensorMap_tmul, one_smul]

end Descend

theorem vertexToE_comap_pow
    (hm : Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u) = maximalIdeal O) (j : ℕ) :
    ((vertexIdealE x Y u N n) ^ j).comap (vertexToE x Y N n) = (vertexIdealO x Y u N n) ^ j := by
  classical
  refine le_antisymm (fun z hz => ?_) ?_
  · rw [Ideal.mem_comap, ← vertexRees_map_vertexIdeal, ← Ideal.map_pow,
      ← vertexRees_toE_comp_includeRight, ← Ideal.map_map,
      Ideal.mem_map_iff_of_surjective _ (vertexRees_toE_surjective x Y N n)] at hz
    obtain ⟨t, ht, hte⟩ := hz
    have h1 : t = (1 : Completion O) ⊗ₜ[O] z := by
      apply vertexRees_tensorMap_injective x Y N n
      rw [← vertexRees_toE_coe, hte, vertexRees_toE_comp_includeRight, vertexRees_tensorMap_tmul,
        one_smul]
    have hker := Algebra.TensorProduct.lTensor_ker (A := Completion O)
      (Ideal.Quotient.mkₐ O ((vertexIdealO x Y u N n) ^ j))
      (Ideal.Quotient.mkₐ_surjective O _)
    have hk : RingHom.ker (Ideal.Quotient.mkₐ O ((vertexIdealO x Y u N n) ^ j)) =
        (vertexIdealO x Y u N n) ^ j := by
      ext a
      simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
    rw [hk] at hker
    have ht' : t ∈ RingHom.ker (Algebra.TensorProduct.map (AlgHom.id O (Completion O))
        (Ideal.Quotient.mkₐ O ((vertexIdealO x Y u N n) ^ j))) := by
      rw [hker]
      exact ht
    rw [h1, RingHom.mem_ker] at ht'
    have hff : Module.FaithfullyFlat O (Completion O) :=
      Module.FaithfullyFlat.of_flat_of_isLocalHom
    have h2 := (Module.FaithfullyFlat.one_tmul_eq_zero_iff (R := O) (A := Completion O)
      (m := Ideal.Quotient.mkₐ O ((vertexIdealO x Y u N n) ^ j) z)).mp (by simpa using ht')
    rwa [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at h2
  · rw [← vertexRees_map_vertexIdeal, ← Ideal.map_pow]
    exact Ideal.le_comap_map

theorem vertexToE_surjective_mod_pow
    (hm : Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u) = maximalIdeal O) (j : ℕ) :
    Function.Surjective
      ((Ideal.Quotient.mk ((vertexIdealE x Y u N n) ^ j)).comp (vertexToE x Y N n)) := by
  classical
  have hres := AdicCompletion.residueField_map_bijective O
  have hmD : (maximalIdeal O).map (algebraMap O (Completion O)) = maximalIdeal (Completion O) :=
    (AdicCompletion.maximalIdeal_eq_map (R := O)).symm

  have hgen : (maximalIdeal (Completion O)).map
      (algebraMap (Completion O) (vertexAlgebraE x Y N n)) ≤ vertexIdealE x Y u N n := by
    rw [← hmD, Ideal.map_map, Ideal.map_le_iff_le_comap]
    intro c hc
    rw [← hm] at hc
    refine Submodule.span_induction (p := fun c _ => c ∈ Ideal.comap
      ((algebraMap (Completion O) (vertexAlgebraE x Y N n)).comp (algebraMap O (Completion O)))
      (vertexIdealE x Y u N n)) ?_ ?_ ?_ ?_ hc
    rotate_left
    · exact Ideal.zero_mem _
    · intro a b _ _ ha hb
      exact Ideal.add_mem _ ha hb
    · intro r a _ ha
      exact Ideal.mul_mem_left _ r ha
    rintro _ ((⟨i, rfl⟩ | ⟨j', rfl⟩) | ⟨t, rfl⟩)
    · have hx : (algebraMap (Completion O) (vertexAlgebraE x Y N n)).comp
          (algebraMap O (Completion O)) (x i) =
          vertexX _ _ N n i * vertexT _ _ N n ^ N := by
        apply Subtype.ext
        change AddMonoidAlgebra.single 0 (algebraMap O (Completion O) (x i)) =
          AddMonoidAlgebra.single (fun _ => -(N : ℤ)) (algebraMap O (Completion O) (x i)) *
            AddMonoidAlgebra.single (Pi.single 0 1) 1 ^ N
        rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, one_pow, mul_one]
        congr 1
        funext a
        fin_cases a
        simp
      rw [Ideal.mem_comap, hx]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inl (Or.inr ⟨i, rfl⟩)))
    · have hY : (algebraMap (Completion O) (vertexAlgebraE x Y N n)).comp
          (algebraMap O (Completion O)) (Y j') =
          vertexY _ _ N n j' * vertexT _ _ N n ^ n j' := by
        apply Subtype.ext
        change AddMonoidAlgebra.single 0 (algebraMap O (Completion O) (Y j')) =
          AddMonoidAlgebra.single (fun _ => -(n j' : ℤ)) (algebraMap O (Completion O) (Y j')) *
            AddMonoidAlgebra.single (Pi.single 0 1) 1 ^ n j'
        rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, one_pow, mul_one]
        congr 1
        funext a
        fin_cases a
        simp
      rw [Ideal.mem_comap, hY]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inr ⟨j', rfl⟩))
    · exact Ideal.subset_span (Or.inl (Or.inl (Or.inl ⟨t, rfl⟩)))
  have hmDj : ∀ δ ∈ maximalIdeal (Completion O) ^ j,
      algebraMap (Completion O) (vertexAlgebraE x Y N n) δ ∈ (vertexIdealE x Y u N n) ^ j := by
    intro δ hδ
    have : (maximalIdeal (Completion O) ^ j).map
        (algebraMap (Completion O) (vertexAlgebraE x Y N n)) ≤ (vertexIdealE x Y u N n) ^ j := by
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono hgen j
    exact this (Ideal.mem_map_of_mem _ hδ)
  have happrox : ∀ δ : Completion O, ∃ c : O,
      δ - algebraMap O (Completion O) c ∈ maximalIdeal (Completion O) ^ j := by
    intro δ
    have fg := (maximalIdeal O).fg_of_isNoetherianRing
    obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _ (δ.val j)
    refine ⟨c, ?_⟩
    rw [AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow, ← Submodule.restrictScalars_mem O,
      ← Ideal.smul_top_eq_map, AdicCompletion.pow_smul_top_eq_ker_eval fg, LinearMap.mem_ker,
      map_sub, AdicCompletion.algebraMap_apply, AdicCompletion.eval_of, sub_eq_zero]
    exact hc.symm
  have H : ∀ t : Completion O ⊗[O] vertexAlgebra x Y N n, ∃ a : vertexAlgebra x Y N n,
      vertexRees_toE x Y N n t - vertexToE x Y N n a ∈ (vertexIdealE x Y u N n) ^ j := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul d a =>
      obtain ⟨c, hc⟩ := happrox d
      refine ⟨algebraMap O (vertexAlgebra x Y N n) c * a, ?_⟩
      have heq : vertexRees_toE x Y N n (d ⊗ₜ a) -
          vertexToE x Y N n (algebraMap O (vertexAlgebra x Y N n) c * a) =
          algebraMap (Completion O) (vertexAlgebraE x Y N n) (d - algebraMap O (Completion O) c) *
            vertexToE x Y N n a := by
        apply Subtype.ext
        simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, vertexRees_toE_coe,
          vertexRees_tensorMap_tmul, map_mul, map_sub, Subalgebra.coe_algebraMap]
        have hc' : ((vertexToE x Y N n (algebraMap O (vertexAlgebra x Y N n) c) :
            vertexAlgebraE x Y N n) : Laurent (Completion O) 1) =
            algebraMap (Completion O) (Laurent (Completion O) 1) (algebraMap O (Completion O) c) := by
          rw [vertexToE_apply]
          simp [AddMonoidAlgebra.coe_algebraMap]
        rw [hc', Algebra.smul_def, sub_mul]
      rw [heq]
      exact Ideal.mul_mem_right _ _ (hmDj _ hc)
    | add t s ht hs =>
      obtain ⟨a, ha⟩ := ht
      obtain ⟨b, hb⟩ := hs
      refine ⟨a + b, ?_⟩
      have : vertexRees_toE x Y N n (t + s) - vertexToE x Y N n (a + b) =
          (vertexRees_toE x Y N n t - vertexToE x Y N n a) +
            (vertexRees_toE x Y N n s - vertexToE x Y N n b) := by
        rw [map_add, map_add]; ring
      rw [this]
      exact Ideal.add_mem _ ha hb
  intro q
  obtain ⟨e, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨t, rfl⟩ := vertexRees_toE_surjective x Y N n e
  obtain ⟨a, ha⟩ := H t
  exact ⟨a, (Ideal.Quotient.eq.mpr ha).symm⟩

end E

end Descent

end LargeCharacteristic

end
