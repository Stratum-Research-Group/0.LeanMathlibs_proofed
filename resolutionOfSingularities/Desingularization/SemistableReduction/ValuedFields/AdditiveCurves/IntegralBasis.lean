import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.DistanceSet
open Polynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves

open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.AdmissibleBasis in
theorem integralBasis_exists : windowBasis.{u} := by
  intro M _ _ K' K1 e s θ g hG hs1 hg hgc hgθ hg' hK1
  set E := K' ⊔ Subfield.closure (Set.range s) with hE
  have hgI : IntegralPart E 1 g := fun i => hgc i
  obtain ⟨hθ, r, hr, hon, happ⟩ := exists_newton_data E hg hgI hgθ hg'
  have hKE : K' ≤ E := le_sup_left
  have hsE : ∀ i, s i ∈ E := fun i => (le_sup_right : _ ≤ E) (Subfield.subset_closure ⟨i, rfl⟩)
  set T := polynomialField E θ hg (fun i => (hgc i).1) hgθ with hT
  have hMemT : ∀ y ∈ E, y ∈ T := fun y hy => ⟨C y, (mem_lifts_iff _).2 fun i => by
    rw [coeff_C]; split_ifs
    · exact hy
    · exact E.zero_mem, by rw [eval_C]⟩
  have hgenT : K' ⊔ Subfield.closure (insert θ (Set.range s)) ≤ T := by
    refine sup_le (fun x hx => hMemT x (hKE hx)) ?_
    rw [Subfield.closure_le]
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact ⟨X, X_mem_lifts _, by rw [eval_X]⟩
    · exact hMemT _ (hsE i)
  have hK1D : ∀ x ∈ K1, x ∈ BasisSet E θ r := by
    intro x hx
    rw [← SetLike.mem_coe, hK1, Metric.mem_closure_iff] at hx
    refine distanceSet_of_approx fun ε hε => ?_
    obtain ⟨y, hy, hd⟩ := hx ε hε
    obtain ⟨f, hf, rfl⟩ := hgenT hy
    exact ⟨_, distanceSet_poly hθ hr happ ((mem_lifts_iff _).1 hf), by rwa [← dist_eq_norm]⟩
  have hθK1 : ∀ n : ℕ, θ ^ n ∈ K1 := by
    intro n
    rw [← SetLike.mem_coe, hK1]
    refine subset_closure (pow_mem ?_ n)
    exact (le_sup_right : _ ≤ K' ⊔ _) (Subfield.subset_closure (Set.mem_insert _ _))
  refine ⟨r, fun i => θ ^ (i : ℕ), fun i => ⟨hθK1 _, by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hθ⟩, ?_, ?_⟩
  · intro a i I
    calc ‖(((a i).coeff I : K') : M)‖ ≤ ‖MvPolynomial.aeval s (a i)‖ := gaussNorm_le hG (a i) I
      _ ≤ ‖∑ i' : Fin r, MvPolynomial.aeval s (a i') * θ ^ (i' : ℕ)‖ :=
          hon (fun i' => MvPolynomial.aeval s (a i')) (fun i' => aeval_mem hKE hsE _) i
      _ = ‖∑ i' : Fin r, θ ^ (i' : ℕ) * MvPolynomial.aeval s (a i')‖ := by simp_rw [mul_comm]
  · intro x hx ε hε
    obtain ⟨b, hb, hxb⟩ := hK1D x hx ε hε
    obtain ⟨a, h, hh, hab⟩ := exists_common_denominator b (fun i => le_fractionField hG hs1 (hE ▸ hb i))
    refine ⟨a, h, hh, ?_⟩
    convert hxb using 3
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hab i]; ring

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves
