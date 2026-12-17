import Foliation.AllRanks.Global.LocalGoodness.ValuationRingTensorEmbedding
import Foliation.AllRanks.Global.InvariantIdeals.EtaleLogDerivationFreeness

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open InvariantIdeals TensorProduct

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem flat_of_isEtaleInclusion {C' Cc : Subalgebra k E} (h : C' ≤ Cc) (het : IsEtaleInclusion h) :
    letI := subalgebraInclusionAlgebra h; Module.Flat C' Cc := by
  letI := subalgebraInclusionAlgebra h
  haveI : Algebra.Etale C' Cc := het
  infer_instance

theorem exists_prime_over_in_tensor_of_isEtaleInclusion {C' O Cc : Subalgebra k E} (hO : C' ≤ O) (h : C' ≤ Cc) (hOL : ∀ x ∈ O, x ∈ fractionFieldIn C')
    (het : IsEtaleInclusion h) (m : Ideal O) [m.IsMaximal] (Q : Ideal Cc) [Q.IsPrime]
    (hmQ : m.comap (Subalgebra.inclusion hO).toRingHom = Q.comap (Subalgebra.inclusion h).toRingHom) :
    ∃ B : Subalgebra k E, ∃ hOB : O ≤ B, Cc ≤ B ∧ (∀ x ∈ B, x ∈ fractionFieldIn Cc) ∧
      ∃ q : Ideal B, q.IsPrime ∧ ∀ o : O, (Subalgebra.inclusion hOB o ∈ q ↔ o ∈ m) := by
  letI := subalgebraInclusionAlgebra hO; letI := subalgebraInclusionAlgebra h
  haveI : (Q.comap (algebraMap C' Cc)).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨M, hM, hMm⟩ := exists_prime_tensorProduct_lying_over (R := C') (A := O) (B := Cc)
    (Q.comap (algebraMap C' Cc)) m hmQ Q rfl
  have hinj := subalgebraTensorMulMap_injective hO h hOL (flat_of_isEtaleInclusion h het)
  set Φ := subalgebraTensorMulMap hO h with hΦ
  let e : (O ⊗[C'] Cc) ≃ₐ[C'] Φ.range := AlgEquiv.ofInjective Φ hinj
  let B : Subalgebra k E := Φ.range.restrictScalars k
  have hmemB : ∀ t, Φ t ∈ B := fun t => ⟨t, rfl⟩
  have hOB : O ≤ B := fun o ho => by
    have := hmemB ((⟨o, ho⟩ : O) ⊗ₜ[C'] (1 : Cc))
    rwa [hΦ, subalgebraTensorMulMap_tmul, OneMemClass.coe_one, mul_one] at this
  have hCB : Cc ≤ B := fun c hc => by
    have := hmemB ((1 : O) ⊗ₜ[C'] (⟨c, hc⟩ : Cc))
    rwa [hΦ, subalgebraTensorMulMap_tmul, OneMemClass.coe_one, one_mul] at this
  have hfrac : ∀ x ∈ B, x ∈ fractionFieldIn Cc := by
    rintro x ⟨t, rfl⟩
    show Φ t ∈ fractionFieldIn Cc
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul o c =>
      rw [hΦ, subalgebraTensorMulMap_tmul]
      exact mul_mem (fractionFieldIn_le_of_le h (hOL o o.2)) (IntermediateField.subset_adjoin k _ c.2)
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  let rB : B →+* Φ.range :=
    { toFun := fun x => ⟨x.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  refine ⟨B, hOB, hCB, hfrac, M.comap ((e.symm : Φ.range →+* O ⊗[C'] Cc).comp rB), Ideal.comap_isPrime _ _,
    fun o => ?_⟩
  have he : rB (Subalgebra.inclusion hOB o) = e (o ⊗ₜ[C'] (1 : Cc)) := by
    apply Subtype.ext
    show (o : E) = Φ (o ⊗ₜ[C'] (1 : Cc))
    rw [hΦ, subalgebraTensorMulMap_tmul, OneMemClass.coe_one, mul_one]
  rw [Ideal.mem_comap, RingHom.comp_apply, he]
  have h1 : (e.symm : Φ.range →+* O ⊗[C'] Cc) (e (o ⊗ₜ[C'] (1 : Cc))) = o ⊗ₜ[C'] (1 : Cc) := e.symm_apply_apply _
  rw [h1, ← hMm]
  rfl

end Foliation.AllRanks.Global.LocalGoodness
