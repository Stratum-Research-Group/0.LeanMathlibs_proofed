import Desingularization.WeakFactorization.Fans.ConcavePerturbation
import Desingularization.WeakFactorization.Fans.CircuitPolynomials
import Desingularization.WeakFactorization.Fans.SliceEnds
import Desingularization.WeakFactorization.Fans.SliceConstancy
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans
open Desingularization.WeakFactorization

variable {m : ℕ}

theorem exists_small_pos_not_mem (B : Finset ℚ) {δ₀ : ℚ} (hδ₀ : 0 < δ₀) : ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧ δ ∉ B := by
  obtain ⟨δ, hδmem, hδB⟩ := (Set.Ioc_infinite hδ₀).exists_notMem_finset B
  exact ⟨δ, hδmem.1, hδmem.2, hδB⟩

private theorem exists_pos_le_on_finset {α : Type*} (T : Finset α) (f : α → ℚ) :
    (∀ p ∈ T, 0 < f p) → ∃ δ > 0, ∀ p ∈ T, δ ≤ f p := by
  refine Finset.induction_on T ?_ ?_
  · intro _
    exact ⟨1, one_pos, by simp⟩
  · intro a T ha ih hf
    obtain ⟨δ, hδ, hle⟩ := ih (fun p hp => hf p (Finset.mem_insert_of_mem hp))
    refine ⟨min δ (f a), lt_min hδ (hf a (Finset.mem_insert_self a T)), ?_⟩
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hle p hp)

theorem exists_generic_function : GenericFunctionExists := by
  intro m Δ₀ S F hp
  obtain ⟨e, he⟩ := exists_injective_nat (Fin (m + 1) → ℤ)
  obtain ⟨t, ht⟩ := exists_separating_value S he
  set h : (Fin (m + 1) → ℤ) → ℚ := fun v => t ^ (e v) with hh
  have hsmall : ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ σ₀ ∈ Δ₀.cones, ∀ σ ∈ S.cones,
      projRat '' rationalCone σ ⊆ rationalCone σ₀ → σ.card = σ₀.card + 1 →
      ∃ ℓ' : (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ, ∀ x ∈ S.support, projRat x ∈ rationalCone σ₀ →
        F x + δ * piecewiseLinearExtension S h x ≤ ℓ' x ∧
          (F x + δ * piecewiseLinearExtension S h x = ℓ' x ↔ x ∈ rationalCone σ) := by
    let P : Finset (Fin m → ℤ) × Finset (Fin (m + 1) → ℤ) → Prop := fun p =>
      p.1 ∈ Δ₀.cones ∧ p.2 ∈ S.cones ∧ projRat '' rationalCone p.2 ⊆ rationalCone p.1 ∧ p.2.card = p.1.card + 1
    have hex : ∀ p, P p → ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ ℓ' : (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ,
        ∀ x ∈ S.support, projRat x ∈ rationalCone p.1 →
          F x + δ * piecewiseLinearExtension S h x ≤ ℓ' x ∧
            (F x + δ * piecewiseLinearExtension S h x = ℓ' x ↔ x ∈ rationalCone p.2) :=
      fun p hP => exists_perturbation_concave_at_cone hp h hP.1 hP.2.1 hP.2.2.1 hP.2.2.2
    let f : Finset (Fin m → ℤ) × Finset (Fin (m + 1) → ℤ) → ℚ := fun p =>
      if hP : P p then Classical.choose (hex p hP) else 1
    have hf : ∀ p (hP : P p), f p = Classical.choose (hex p hP) := fun p hP => dif_pos hP
    have hfpos : ∀ p ∈ Δ₀.cones ×ˢ S.cones, 0 < f p := by
      intro p _
      by_cases hP : P p
      · rw [hf p hP]
        exact (Classical.choose_spec (hex p hP)).1
      · rw [show f p = 1 from dif_neg hP]
        exact one_pos
    obtain ⟨δ₀, hδ₀, hle⟩ := exists_pos_le_on_finset _ f hfpos
    refine ⟨δ₀, hδ₀, ?_⟩
    intro δ hδ hδle σ₀ hσ₀ σ hσ hsub hcard
    have hP : P (σ₀, σ) := ⟨hσ₀, hσ, hsub, hcard⟩
    have h1 := hle (σ₀, σ) (Finset.mem_product.mpr ⟨hσ₀, hσ⟩)
    rw [hf _ hP] at h1
    exact (Classical.choose_spec (hex _ hP)).2 δ hδ (hδle.trans h1)
  obtain ⟨δ₀, hδ₀, hconc⟩ := hsmall
  let C := S.cones.filter (fun σ => IsFanCircuit S σ)
  let A : Finset (Fin (m + 1) → ℤ) → ℚ := fun σ => ∑ v ∈ σ, circuitCoeff S σ v * F (toRatVec v)
  let Bv : Finset (Fin (m + 1) → ℤ) → ℚ := fun σ => ∑ v ∈ σ, circuitCoeff S σ v * t ^ (e v)
  let bad : Finset ℚ := (C ×ˢ C).image (fun p => (A p.2 - A p.1) / (Bv p.1 - Bv p.2))
  obtain ⟨δ, hδ, hδle, hδbad⟩ := exists_small_pos_not_mem bad hδ₀
  refine ⟨fun x => F x + δ * piecewiseLinearExtension S h x, ?_, ?_⟩
  · exact
      { lies_over := hp.lies_over
        linear_on_cones := perturbation_linear_on_cones hp h δ
        supporting_linear := fun σ₀ hσ₀ σ hσ hsub hcard => hconc δ hδ hδle σ₀ hσ₀ σ hσ hsub hcard
        exists_full_cone_over := hp.exists_full_cone_over
        convex_support_over := hp.convex_support_over }
  · intro σ σ' hc hc' hne ℓ ℓ' hl hl'
    have key : ∀ τ, IsFanCircuit S τ → ∀ L : (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ,
        LinearOnCone (fun x => F x + δ * piecewiseLinearExtension S h x) τ L → L vertical = A τ + δ * Bv τ := by
      intro τ hτ L hL
      rw [vertical_slope_formula (circuitCoeff_spec hτ).1 hL]
      simp only [A, Bv, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun v hv => ?_)
      rw [piecewiseLinearExtension_ray S h hτ.1 hv, hh]
      ring
    rw [key σ hc ℓ hl, key σ' hc' ℓ' hl']
    intro heq
    apply hδbad
    have hB : Bv σ - Bv σ' ≠ 0 := sub_ne_zero.mpr (ht σ σ' hc hc' hne)
    refine Finset.mem_image.mpr ⟨(σ, σ'), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hc.1, hc⟩, Finset.mem_filter.mpr ⟨hc'.1, hc'⟩⟩, ?_⟩
    show (A σ' - A σ) / (Bv σ - Bv σ') = δ
    rw [div_eq_iff hB]
    linear_combination -heq

end Desingularization.WeakFactorization.Fans
