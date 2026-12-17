import Desingularization.LogResolution.ThickLocalUniformization.TwistTaylorSeries
import Desingularization.LogResolution.ThickLocalUniformization.SharpClosurePBasisDefs
import Desingularization.LogResolution.ThickLocalUniformization.FrobeniusPresentation
open MvPolynomial

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZeros

theorem mapMemSharpClosureOfPBasis : MapMemSharpClosureOfPBasis.{u} := by
  intro p e hp Ω _ _ _ κ L _ t₀ K _ _ _ hκ htr hF D t ht g ρ hρ hcl hL hgt
  classical
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap κ K).injective p
  haveI : CharP Ω p := charP_of_injective_ringHom g.injective p
  obtain ⟨s, f, M, h, σ, P, hf, hσ, hP, hfr⟩ := Desingularization.LogResolution.ThickLocalUniformization.FrobeniusPresentationApprox.exists_generators_frobenius_presentation p κ K hF t ht
  let χ : κ →+* Ω := g.comp (algebraMap κ K)
  let z : Fin e → Ω := fun b => χ (t₀.s b) - t₀.s b
  have hz : ∀ b, ‖z b‖ < 1 := fun b => (hcl _).trans_lt hρ
  have hχ : IsTwist t₀ κ.subtype z χ := ⟨fun b => by simp [z], ρ, hρ, hcl⟩
  let H : Fin M ⊕ Fin e → K := Sum.elim h fun b => algebraMap κ K (t₀.s b)
  let P' : Fin M ⊕ Fin e → (Fin D → Fin p) → MvPolynomial (Fin M) κ :=
    Sum.elim P fun b I => ∑ u ∈ s, C (f (t₀.s b) u) * P (σ u) I
  have hH : ∀ v, H v = ∑ I, pMonomial p t I * aeval h (P' v I) ^ p := by
    rintro (i | b)
    · exact hP i
    · change algebraMap κ K (t₀.s b) = ∑ I, pMonomial p t I * aeval h (∑ u ∈ s, C (f (t₀.s b) u) * P (σ u) I) ^ p
      conv_lhs => rw [hf (t₀.s b), map_sum]
      simp only [map_sum, map_mul, aeval_C, sum_pow_char, mul_pow, Finset.mul_sum, map_pow]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [← hσ u hu, hP (σ u), Finset.mul_sum]
      exact Finset.sum_congr rfl fun I _ => by ring
  have hmon : ∀ I, g (pMonomial p t I) ∈ sharpClosureSubfield κ L := fun I => by
    rw [pMonomial, map_prod]
    exact prod_mem fun i _ => by rw [map_pow]; exact pow_mem (hgt i) _
  let o : Fin M ⊕ Fin e → sharpClosureSubfield κ L := Sum.elim (fun _ => 0) fun b => ⟨t₀.s b, mem_sharpClosure_of_mem (hκ (t₀.s b).2)⟩
  let y : Fin M ⊕ Fin e → Ω := Sum.elim (fun i => g (h i)) z
  have hy : ∀ v, y v + o v = g (H v) := by
    rintro (i | b) <;> simp [y, o, H, z, χ]
  let R := Σ x : (Fin M ⊕ Fin e) × (Fin D → Fin p), (P' x.1 x.2).support
  let φ : R → MvPowerSeries (Fin e) κ := fun l => t₀.T ((P' l.1.1 l.1.2).coeff l.2)
  let r : Fin M ⊕ R → (Fin M ⊕ Fin e) ⊕ R := Sum.map .inl id
  let Q : Fin M ⊕ Fin e → (Fin D → Fin p) → MvPolynomial ((Fin M ⊕ Fin e) ⊕ R) (sharpClosureSubfield κ L) :=
    fun v I => rename r (NondegenerateZeros.liftCoeffs (P' v I) fun d => (⟨(v, I), d⟩ : R))
  have hv : evalVars (ν := fun _ : R => Fin e) (fun _ => Sum.inr) φ y ∘ r =
      Sum.elim (fun i => g (h i)) fun l : R => χ ((P' l.1.1 l.1.2).coeff l.2) := by
    funext v
    rcases v with i | l
    · rfl
    · exact (apply_eq_evalSeries_taylorMap_of_isTwist htr t₀ z hz χ hχ _).symm
  have hQ : ∀ v I, eval₂ (sharpClosureSubfield κ L).subtype (evalVars (ν := fun _ : R => Fin e) (fun _ => Sum.inr) φ y) (Q v I) =
      g (aeval h (P' v I)) := fun v I => by
    rw [eval₂_rename, hv, (eval_liftCoeffs_and_directionalDeriv_liftCoeffs χ _ (P' v I) _ _ (fun _ => rfl) _ 0).1, aeval_def, eval₂_comp_left]
    rfl
  have key : IsNondegenerateZero (L := sharpClosureSubfield κ L) (ν := fun _ : R => Fin e) (fun _ => Sum.inr) φ
      (fun v => X (.inl v) + C (o v) - ∑ I, C ⟨g (pMonomial p t I), hmon I⟩ * Q v I ^ p) y (closure (L : Set Ω)) := by
    refine ⟨?_, fun _ b => hz b, fun v => ?_, fun u hu => funext fun v => ?_⟩
    · rintro (i | b)
      · exact hL _
      · exact mem_closure_iff_mem_topologicalClosure.2 (sub_mem (mem_closure_iff_mem_topologicalClosure.1 (hL _)) (mem_closure_iff_mem_topologicalClosure.1 (subset_closure (hκ (t₀.s b).2))))
    · rw [eval₂_sub, eval₂_add, eval₂_X, eval₂_C, eval₂_sum]
      simp only [eval₂_mul, eval₂_C, eval₂_pow, hQ]
      change y v + o v - _ = 0
      rw [hy, hH, map_sum, sub_eq_zero]
      exact Finset.sum_congr rfl fun I _ => by simp
    · have := hu v
      rw [directionalDeriv_sub, directionalDeriv_add, directionalDeriv_X, directionalDeriv_C, directionalDeriv_sum] at this
      simpa [directionalDeriv_pow_char, tangentVector] using this
  have hyS : ∀ v, y v ∈ sharpClosureSubfield κ L := mem_sharpClosure_of_coeffs_subset_sharpClosure (fun _ hx => hx) key
  have hA : ∀ a ∈ Algebra.adjoin κ (Set.range h), g a ∈ sharpClosureSubfield κ L := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hyS (.inl i)
    | algebraMap c => exact apply_mem_sharpClosure_of_isTwist hκ htr t₀ z (fun b => ⟨hyS (.inr b), hz b⟩) χ hχ c
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  intro x
  obtain ⟨a, ha, b, hb, hb0, hx⟩ := hfr x
  have : g x = g a / g b := by rw [← hx, map_mul, mul_div_assoc, div_self ((map_ne_zero g).2 hb0), mul_one]
  rw [this]
  exact (div_mem (hA a ha) (hA b hb) : _ ∈ sharpClosureSubfield κ L)

end Desingularization.LogResolution.ThickLocalUniformization
