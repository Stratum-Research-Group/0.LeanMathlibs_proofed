import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.CenterLocalization
open scoped NNReal IntermediateField
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

universe u

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {k : Type u} [Field k] [Algebra k Ω] (S : Subalgebra k Ω)

theorem div_approx_sq_of_approx_pow (hS1 : ∀ s ∈ S, w s ≤ 1) (hinv : ∀ s ∈ S, w s = 1 → s⁻¹ ∈ S) {ζ β u u₀ β₀ : Ω} {n : ℕ}
    (hζ : ζ ∈ S) (hζ1 : w ζ < 1) (hβ : β ≠ 0) (hβn : ζ ^ n / β ∈ S) (hu : u / β ∈ S)
    (hu0 : ∃ d ∈ S, u = u₀ + ζ ^ (2 * n + 2) * d) (hβ0 : ∃ d ∈ S, β = β₀ + ζ ^ (2 * n + 2) * d) :
    β₀ ≠ 0 ∧ β₀ / β ∈ S ∧ β / β₀ ∈ S ∧ w (β₀ / β) = 1 ∧ ∃ d ∈ S, u / β = u₀ / β₀ + ζ ^ 2 * d := by
  obtain ⟨d, hd, rfl⟩ := hu0
  obtain ⟨d', hd', rfl⟩ := hβ0
  have htS : ζ ^ n / (β₀ + ζ ^ (2 * n + 2) * d') ∈ S := hβn
  have hx : ζ ^ (n + 2) * (ζ ^ n / (β₀ + ζ ^ (2 * n + 2) * d')) * d' ∈ S :=
    S.mul_mem (S.mul_mem (S.pow_mem hζ _) htS) hd'
  have hq : β₀ / (β₀ + ζ ^ (2 * n + 2) * d') =
      1 - ζ ^ (n + 2) * (ζ ^ n / (β₀ + ζ ^ (2 * n + 2) * d')) * d' := by
    field_simp
    ring
  have hw1 : w (ζ ^ (n + 2) * (ζ ^ n / (β₀ + ζ ^ (2 * n + 2) * d')) * d') < 1 := by
    rw [map_mul, map_mul, map_pow]
    have h1 : w ζ ^ (n + 2) < 1 := pow_lt_one₀ zero_le hζ1 (by omega)
    calc w ζ ^ (n + 2) * w (ζ ^ n / (β₀ + ζ ^ (2 * n + 2) * d')) * w d' ≤ w ζ ^ (n + 2) * 1 * 1 := by
          gcongr
          · exact hS1 _ htS
          · exact hS1 _ hd'
      _ < 1 := by simpa using h1
  have hqw : w (β₀ / (β₀ + ζ ^ (2 * n + 2) * d')) = 1 := by
    rw [hq]; exact Valuation.map_one_sub_of_lt w hw1
  have hqS : β₀ / (β₀ + ζ ^ (2 * n + 2) * d') ∈ S := by rw [hq]; exact S.sub_mem S.one_mem hx
  have hβ00 : β₀ ≠ 0 := by
    intro h; rw [h, zero_div, map_zero] at hqw; exact zero_ne_one hqw
  have hinvS : (β₀ + ζ ^ (2 * n + 2) * d') / β₀ ∈ S := by
    have := hinv _ hqS hqw; rwa [inv_div] at this
  refine ⟨hβ00, hqS, hinvS, hqw, ζ ^ n * (ζ ^ n / (β₀ + ζ ^ (2 * n + 2) * d')) *
    ((β₀ + ζ ^ (2 * n + 2) * d') / β₀) * (d - (u₀ + ζ ^ (2 * n + 2) * d) / (β₀ + ζ ^ (2 * n + 2) * d') * d'),
    S.mul_mem (S.mul_mem (S.mul_mem (S.pow_mem hζ _) htS) hinvS) (S.sub_mem hd (S.mul_mem hu hd')), ?_⟩
  field_simp
  ring

theorem exists_approx_sq_of_mem_centerLocalization_adjoin (hS1 : ∀ s ∈ S, w s ≤ 1) (hinv : ∀ s ∈ S, w s = 1 → s⁻¹ ∈ S) (C : Subalgebra k Ω)
    (hCS : Desingularization.LogResolution.LocalMonomialization.centerLocalization w C ⊆ S) {ζ : Ω} (hζ : ζ ∈ S) (hζ1 : w ζ < 1) (κ₂ : Subfield Ω) (G : Set Ω)
    (hκS : ∀ a : κ₂, (a : Ω) ∈ S) (hGS : G ⊆ S)
    (hκ : ∀ a : κ₂, ∃ c ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w C, ∃ d ∈ S, (a : Ω) = c + ζ ^ 2 * d)
    (hG : ∀ g ∈ G, ∃ c ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w C, ∃ d ∈ S, g = c + ζ ^ 2 * d) :
    ∀ f ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w (Algebra.adjoin κ₂ G), ∃ c ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w C, ∃ d ∈ S, f = c + ζ ^ 2 * d := by
  let T : Subalgebra κ₂ Ω :=
    { carrier := {f | ∃ c ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w C, ∃ d ∈ S, f = c + ζ ^ 2 * d}
      mul_mem' := by
        rintro a b ⟨c1, hc1, d1, hd1, rfl⟩ ⟨c2, hc2, d2, hd2, rfl⟩
        exact ⟨c1 * c2, mul_mem_centerLocalization_of_mem w C hc1 hc2, d1 * c2 + c1 * d2 + ζ ^ 2 * d1 * d2,
          S.add_mem (S.add_mem (S.mul_mem hd1 (hCS hc2)) (S.mul_mem (hCS hc1) hd2))
            (S.mul_mem (S.mul_mem (S.pow_mem hζ 2) hd1) hd2), by ring⟩
      add_mem' := by
        rintro a b ⟨c1, hc1, d1, hd1, rfl⟩ ⟨c2, hc2, d2, hd2, rfl⟩
        exact ⟨c1 + c2, add_mem_centerLocalization_of_mem w C hc1 hc2, d1 + d2, S.add_mem hd1 hd2, by ring⟩
      algebraMap_mem' := fun a => hκ a }
  have hle : Algebra.adjoin κ₂ G ≤ T := Algebra.adjoin_le (fun g hg => hG g hg)
  rintro f ⟨g, hg, h, hh, hw, rfl⟩
  obtain ⟨c, hc, d, hd, rfl⟩ := hle hg
  obtain ⟨c', hc', d', hd', hce⟩ := hle hh
  subst hce
  have hc'S : c' ∈ S := hCS hc'
  have hcS : c ∈ S := hCS hc
  have e1 : w (ζ ^ 2 * d') < w (c' + ζ ^ 2 * d') := by
    rw [hw, map_mul, map_pow]
    have h1 : w ζ ^ 2 < 1 := pow_lt_one₀ zero_le hζ1 (by norm_num)
    calc w ζ ^ 2 * w d' ≤ w ζ ^ 2 * 1 := by gcongr; exact hS1 _ hd'
      _ < 1 := by simpa using h1
  have hc'w : w c' = 1 := by
    have e1' : w (-(ζ ^ 2 * d')) < w (c' + ζ ^ 2 * d') := by rwa [Valuation.map_neg]
    have := Valuation.map_add_eq_of_lt_left w e1'
    have e2 : c' + ζ ^ 2 * d' + -(ζ ^ 2 * d') = c' := by ring
    rw [e2, hw] at this
    exact this
  have hhS : c' + ζ ^ 2 * d' ∈ S := S.add_mem hc'S (S.mul_mem (S.pow_mem hζ 2) hd')
  have hh0 : c' + ζ ^ 2 * d' ≠ 0 := fun e => by rw [e, map_zero] at hw; exact zero_ne_one hw
  have hc'0 : c' ≠ 0 := fun e => by rw [e, map_zero] at hc'w; exact zero_ne_one hc'w
  have hinvhc : ((c' + ζ ^ 2 * d') * c')⁻¹ ∈ S :=
    hinv _ (S.mul_mem hhS hc'S) (by rw [map_mul, hw, hc'w, one_mul])
  refine ⟨c / c', div_mem_centerLocalization_of_valuation_eq_one w C hc hc' hc'w, (d * c' - c * d') * ((c' + ζ ^ 2 * d') * c')⁻¹,
    S.mul_mem (S.sub_mem (S.mul_mem hd hc'S) (S.mul_mem hcS hd')) hinvhc, ?_⟩
  field_simp
  ring

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion
