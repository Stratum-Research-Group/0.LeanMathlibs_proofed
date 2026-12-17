import Foliation.Curves.GlobalStep.GaloisDescentIntegral

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra GlobalStep Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching

universe u

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L] [FiniteDimensional K L] [IsGalois K L]

section Loc
variable (B : Subalgebra k K) (hB : ∀ x : K, IsIntegral B x → x ∈ B) (Bt : Subalgebra k L)
  (hBt : (Bt : Set L) = integralClosureSet B)
include hBt

theorem algEquiv_apply_mem_of_coe_eq_Ocl (σ : L ≃ₐ[K] L) {x : L} (hx : x ∈ Bt) : σ x ∈ Bt := by
  rw [← SetLike.mem_coe, hBt] at hx ⊢; exact algEquiv_mem_integralClosureSet B σ hx

theorem algebraMap_mem_of_coe_eq_Ocl {b : K} (hb : b ∈ B) : algebraMap K L b ∈ Bt := by
  rw [← SetLike.mem_coe, hBt]; exact algebraMap_mem_integralClosureSet B ⟨b, hb⟩

include hB in
theorem contraction_localizationAt_mem_spec (P : Ideal Bt) [hP : P.IsPrime] : contraction (K := K) (localizationAt Bt P) ∈ spec B := by
  let _ := galoisActionOnIntegralClosure B Bt hBt
  classical
  set R := localizationAt Bt P with hRdef
  have hloc : IsLocalSubalgebra (contraction (K := K) R) := by
    intro x hx
    rcases Localizations.isLocalSubalgebra_localizationAt hP (algebraMap K L x) (mem_contraction_iff_algebraMap_mem.1 hx) with h | h
    · exact Or.inl (isUnitIn_contraction_iff.2 h)
    · exact Or.inr (isUnitIn_contraction_iff.2 (by rw [map_sub, map_one]; exact h))
  refine Localizations.mem_spec_iff.2 ⟨hloc, fun b hb => mem_contraction_iff_algebraMap_mem.2 (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt Bt P (algebraMap_mem_of_coe_eq_Ocl B Bt hBt hb)), ?_⟩
  intro x hx
  obtain ⟨a, b, hbP, hab⟩ := (mem_localizationAt_iff hP).1 (mem_contraction_iff_algebraMap_mem.1 hx)
  have hb0 : (b : L) ≠ 0 := coe_ne_zero_of_not_mem hbP

  let I : Ideal Bt :=
    { carrier := {y | (y : L) * algebraMap K L x ∈ Bt}
      add_mem' := fun {y z} hy hz => by
        show ((y : L) + z) * _ ∈ Bt; rw [add_mul]; exact add_mem hy hz
      zero_mem' := by show (0 : L) * _ ∈ Bt; rw [zero_mul]; exact zero_mem _
      smul_mem' := fun c {y} hy => by
        show ((c : L) * y) * _ ∈ Bt; rw [mul_assoc]; exact mul_mem c.2 hy }
  have hbI : b ∈ I := by
    show (b : L) * algebraMap K L x ∈ Bt
    rw [hab, mul_div_cancel₀ _ hb0]; exact a.2
  have hIst : ∀ (σ : L ≃ₐ[K] L) (y : Bt), y ∈ I → σ • y ∈ I := by
    intro σ y hy
    show σ (y : L) * algebraMap K L x ∈ Bt
    rw [← σ.commutes x, ← map_mul]
    exact algEquiv_apply_mem_of_coe_eq_Ocl B Bt hBt σ hy
  let f : (L ≃ₐ[K] L) → Ideal Bt := fun σ => Ideal.comap (MulSemiringAction.toRingHom _ Bt σ) P
  have hfp : ∀ σ, (f σ).IsPrime := fun σ => Ideal.comap_isPrime _ _
  have hne : ∀ σ, ¬ (I ≤ f σ) := by
    intro σ h
    have := h (hIst σ⁻¹ b hbI)
    apply hbP
    have e : MulSemiringAction.toRingHom _ Bt σ (σ⁻¹ • b) = b := by
      show σ • σ⁻¹ • b = b; rw [smul_inv_smul]
    rw [Ideal.mem_comap, e] at this; exact this
  have hnot : ¬ ((I : Set Bt) ⊆ ⋃ σ ∈ ((Finset.univ : Finset (L ≃ₐ[K] L)) : Set (L ≃ₐ[K] L)), (f σ : Set Bt)) := by
    rw [Ideal.subset_union_prime 1 1 (fun i _ _ _ => hfp i)]
    rintro ⟨σ, -, hσ⟩; exact hne σ hσ
  obtain ⟨d, hdI, hd⟩ := Set.not_subset.1 hnot
  have hdσ : ∀ σ : L ≃ₐ[K] L, σ • d ∉ P := by
    intro σ h
    exact hd (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_univ σ)) (show d ∈ f σ from h))
  have hdic : (d : L) ∈ (integralClosureInField B : Set L) := by rw [integralClosureInField_eq_Ocl, ← hBt]; exact d.2
  obtain ⟨n, hnB, hn⟩ := exists_mem_algebraMap_eq_prod_conjugates B hB hdic

  have hNb : (∏ σ : L ≃ₐ[K] L, σ • d) ∉ P := by
    rw [Ideal.IsPrime.prod_mem_iff]; rintro ⟨σ, -, h⟩; exact hdσ σ h
  have hNcoe : ((∏ σ : L ≃ₐ[K] L, σ • d : Bt) : L) = ∏ σ : L ≃ₐ[K] L, σ (d : L) := by
    show Bt.val (∏ σ : L ≃ₐ[K] L, σ • d) = _; rw [map_prod]; rfl
  have hUN : IsUnitIn R (algebraMap K L n) := by
    rw [hn, ← hNcoe]; exact isUnitIn_localizationAt hNb
  have hUn : IsUnitIn (contraction (K := K) R) n := isUnitIn_contraction_iff.2 hUN
  have hxn : x * n ∈ B := by
    apply mem_of_algebraMap_mem_integralClosureInField' (L := L) B hB
    rw [integralClosureInField_eq_Ocl, ← hBt, SetLike.mem_coe, map_mul, hn,
      ← Finset.mul_prod_erase Finset.univ (fun σ : L ≃ₐ[K] L => σ (d : L)) (Finset.mem_univ 1)]
    show algebraMap K L x * ((d : L) * _) ∈ Bt
    rw [← mul_assoc, mul_comm (algebraMap K L x)]
    refine mul_mem hdI (prod_mem fun σ _ => algEquiv_apply_mem_of_coe_eq_Ocl B Bt hBt σ d.2)
  refine ⟨x * n, hxn, n, hnB, hUn, ?_⟩
  rw [mul_div_cancel_right₀ _ hUn.2.1]

theorem isUnitIn_contraction_localizationAt_iff (P : Ideal Bt) [hP : P.IsPrime] {c : K} (hc : algebraMap K L c ∈ Bt) :
    IsUnitIn (contraction (K := K) (localizationAt Bt P)) c ↔ (⟨_, hc⟩ : Bt) ∉ P := by
  rw [isUnitIn_contraction_iff, Localizations.mem_iff_not_isUnitIn_localizationAt hP]; simp

end Loc

end Foliation.Curves.GlobalStep
