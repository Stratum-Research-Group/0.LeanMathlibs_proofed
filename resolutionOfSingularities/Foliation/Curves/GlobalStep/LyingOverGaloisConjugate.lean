import Foliation.Curves.GlobalStep.ContractionOfLocalization

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Compat.Algebra GlobalStep Compat.Patching

universe u

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L] [FiniteDimensional K L] [IsGalois K L]

section Inv
variable (B : Subalgebra k K) (hB : ∀ x : K, IsIntegral B x → x ∈ B) (Bt : Subalgebra k L)
  (hBt : (Bt : Set L) = integralClosureSet B)
include hB hBt

theorem galois_smulCommClass_and_isInvariant :
    let _ : Algebra B Bt := (baseToIntegralClosure B Bt hBt).toAlgebra
    let _ := galoisActionOnIntegralClosure B Bt hBt
    SMulCommClass (L ≃ₐ[K] L) B Bt ∧ Algebra.IsInvariant B Bt (L ≃ₐ[K] L) := by
  intro _ _
  refine ⟨⟨fun σ a b => ?_⟩, ⟨fun b hb => ?_⟩⟩
  · apply Subtype.ext
    show σ ((algebraMap K L (a : K)) * (b : L)) = algebraMap K L (a : K) * σ (b : L)
    rw [map_mul, σ.commutes]
  · have hfix : ∀ σ : L ≃ₐ[K] L, σ (b : L) = b := fun σ => congrArg Subtype.val (hb σ)
    obtain ⟨c, hc⟩ := exists_algebraMap_eq_of_galois_fixed (K := K) hfix
    have hcB : c ∈ B := by
      apply mem_of_algebraMap_mem_integralClosureInField' (L := L) B hB
      rw [hc, integralClosureInField_eq_Ocl, ← hBt]; exact b.2
    exact ⟨⟨c, hcB⟩, Subtype.ext hc⟩

theorem exists_isPrime_lying_over_of_coe_eq_Ocl (q : Ideal B) [hq : q.IsPrime] :
    ∃ P : Ideal Bt, P.IsPrime ∧ ∀ c : B, baseToIntegralClosure B Bt hBt c ∈ P ↔ c ∈ q := by
  let _ : Algebra B Bt := (baseToIntegralClosure B Bt hBt).toAlgebra
  let _ := galoisActionOnIntegralClosure B Bt hBt
  obtain ⟨hsc, hinv⟩ := galois_smulCommClass_and_isInvariant B hB Bt hBt
  have hint : Algebra.IsIntegral B Bt := Algebra.IsInvariant.isIntegral B Bt (L ≃ₐ[K] L)
  have hinj : Function.Injective (algebraMap B Bt) := by
    intro a b e
    have : algebraMap K L (a : K) = algebraMap K L (b : K) := congrArg Subtype.val e
    exact Subtype.ext ((algebraMap K L).injective this)
  obtain ⟨Q, -, hQ, hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral q (⊥ : Ideal Bt)
    (by
      change Ideal.comap (algebraMap B Bt) ⊥ ≤ q
      rw [Ideal.comap_bot_of_injective _ hinj]
      exact bot_le)
  refine ⟨Q, hQ, fun c => ?_⟩
  rw [← hQc]; rfl

theorem exists_algEquiv_localizationAt_eq_map_of_same_contraction (P P' : Ideal Bt) [hP : P.IsPrime] [hP' : P'.IsPrime]
    (h : ∀ c : B, baseToIntegralClosure B Bt hBt c ∈ P ↔ baseToIntegralClosure B Bt hBt c ∈ P') :
    ∃ σ : L ≃ₐ[K] L, localizationAt Bt P' = (localizationAt Bt P).map ((σ : L →ₐ[K] L).restrictScalars k) := by
  let _ : Algebra B Bt := (baseToIntegralClosure B Bt hBt).toAlgebra
  let _ := galoisActionOnIntegralClosure B Bt hBt
  obtain ⟨hsc, hinv⟩ := galois_smulCommClass_and_isInvariant B hB Bt hBt
  have hu : Ideal.under B P = Ideal.under B P' := by
    ext c; exact h c
  obtain ⟨σ, hσ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq B Bt (L ≃ₐ[K] L) P P' hu
  refine ⟨σ, ?_⟩
  rw [hσ]
  unfold localizationAt
  rw [AlgHom.map_adjoin, Set.image_union]
  congr 2
  · ext y
    constructor
    · intro hy
      refine ⟨σ.symm y, algEquiv_apply_mem_of_coe_eq_Ocl B Bt hBt σ.symm hy, ?_⟩
      show σ (σ.symm y) = y; exact σ.apply_symm_apply y
    · rintro ⟨z, hz, rfl⟩; exact algEquiv_apply_mem_of_coe_eq_Ocl B Bt hBt σ hz
  · ext y
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨((σ⁻¹ • c : Bt) : L)⁻¹, ⟨σ⁻¹ • c, ?_, rfl⟩, ?_⟩
      · intro h'; apply hc
        rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]; exact h'
      · show σ ((σ⁻¹ • c : Bt) : L)⁻¹ = _
        rw [map_inv₀]; congr 1
        show σ (σ⁻¹ (c : L)) = c
        rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
    · rintro ⟨z, ⟨b, hb, rfl⟩, rfl⟩
      refine ⟨σ • b, ?_, ?_⟩
      · intro h'; apply hb
        rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_smul_smul] at h'; exact h'
      · show σ ((b : L))⁻¹ = ((σ • b : Bt) : L)⁻¹
        rw [map_inv₀]; rfl

end Inv

end Foliation.Curves.GlobalStep
