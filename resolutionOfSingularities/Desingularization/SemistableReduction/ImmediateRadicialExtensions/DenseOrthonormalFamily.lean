import Desingularization.SemistableReduction.ImmediateRadicialExtensions.ApproxByPowerSpan
open Polynomial

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields

open Desingularization.SemistableReduction.AlgClosedValuedFields.PowerSpanApproximation in
theorem existsDenseOrthonormalFamilyOfSimpleRoot : ExistsDenseOrthonormalFamilyOfSimpleRoot.{u} := by
  intro M _ _ K' K1 e s θ g hG hs1 hg hgc hgθ hg' hK1
  set E := K' ⊔ Subfield.closure (Set.range s) with hE
  have hgI : HasSmallCoeffsIn E 1 g := fun i => hgc i
  obtain ⟨hθ, r, hr, hon, happ⟩ := norm_le_one_and_exists_approx_power_basis E hg hgI hgθ hg'
  have hKE : K' ≤ E := le_sup_left
  have hsE : ∀ i, s i ∈ E := fun i => (le_sup_right : _ ≤ E) (Subfield.subset_closure ⟨i, rfl⟩)
  set T := adjoinRootSubfield E θ hg (fun i => (hgc i).1) hgθ with hT
  have hESubsetT : ∀ y ∈ E, y ∈ T := fun y hy => ⟨C y, (mem_lifts_subtype_iff _).2 fun i => by
    rw [coeff_C]; split_ifs
    · exact hy
    · exact E.zero_mem, by rw [eval_C]⟩
  have hgenT : K' ⊔ Subfield.closure (insert θ (Set.range s)) ≤ T := by
    refine sup_le (fun x hx => hESubsetT x (hKE hx)) ?_
    rw [Subfield.closure_le]
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact ⟨X, X_mem_lifts _, by rw [eval_X]⟩
    · exact hESubsetT _ (hsE i)
  have hK1D : ∀ x ∈ K1, x ∈ approxByPowerSpan E θ r := by
    intro x hx
    rw [← SetLike.mem_coe, hK1, Metric.mem_closure_iff] at hx
    refine mem_approxByPowerSpan_of_forall_norm_sub_lt fun ε hε => ?_
    obtain ⟨y, hy, hd⟩ := hx ε hε
    obtain ⟨f, hf, rfl⟩ := hgenT hy
    exact ⟨_, eval_mem_approxByPowerSpan hθ hr happ ((mem_lifts_subtype_iff _).1 hf), by rwa [← dist_eq_norm]⟩
  have hθK1 : ∀ n : ℕ, θ ^ n ∈ K1 := by
    intro n
    rw [← SetLike.mem_coe, hK1]
    refine subset_closure (pow_mem ?_ n)
    exact (le_sup_right : _ ≤ K' ⊔ _) (Subfield.subset_closure (Set.mem_insert _ _))
  refine ⟨r, fun i => θ ^ (i : ℕ), fun i => ⟨hθK1 _, by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hθ⟩, ?_, ?_⟩
  · intro a i I
    calc ‖(((a i).coeff I : K') : M)‖ ≤ ‖MvPolynomial.aeval s (a i)‖ := norm_coeff_le_norm_aeval hG (a i) I
      _ ≤ ‖∑ i' : Fin r, MvPolynomial.aeval s (a i') * θ ^ (i' : ℕ)‖ :=
          hon (fun i' => MvPolynomial.aeval s (a i')) (fun i' => aeval_mem_of_le hKE hsE _) i
      _ = ‖∑ i' : Fin r, θ ^ (i' : ℕ) * MvPolynomial.aeval s (a i')‖ := by simp_rw [mul_comm]
  · intro x hx ε hε
    obtain ⟨b, hb, hxb⟩ := hK1D x hx ε hε
    obtain ⟨a, h, hh, hab⟩ := exists_common_unit_denominator b (fun i => sup_closure_le_unitDenominatorFractionField hG hs1 (hE ▸ hb i))
    refine ⟨a, h, hh, ?_⟩
    convert hxb using 3
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hab i]; ring

end Desingularization.SemistableReduction.AlgClosedValuedFields
