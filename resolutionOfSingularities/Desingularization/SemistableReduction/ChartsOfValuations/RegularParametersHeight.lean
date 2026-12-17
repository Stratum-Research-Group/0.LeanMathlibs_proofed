import Desingularization.SemistableReduction.ChartsOfValuations.MonomialDomination
import Desingularization.SemistableReduction.ChartsOfValuations.ValuationIndependence

open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts.RegularChartDimension
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem isUnit_iff_valuation_eq_one (R : Subalgebra k Ω) (h1 : ∀ f ∈ R, w f ≤ 1) (h2 : ∀ f ∈ R, w f = 1 → f⁻¹ ∈ R)
    (f : R) : IsUnit f ↔ w (f : Ω) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have hu : ((u : R) : Ω) * (((u⁻¹ : Rˣ) : R) : Ω) = 1 := by
      rw [← Subalgebra.coe_mul, Units.mul_inv]; rfl
    have a := h1 _ (u : R).2
    have b := h1 _ ((u⁻¹ : Rˣ) : R).2
    have hw := congrArg w hu
    rw [map_mul, map_one] at hw
    by_contra hne
    have hlt : w ((u : R) : Ω) < 1 := lt_of_le_of_ne a hne
    have := mul_lt_one_of_nonneg_of_lt_one_left (by positivity) hlt b
    rw [hw] at this
    exact lt_irrefl _ this
  · intro hf
    have h0 : (f : Ω) ≠ 0 := by intro h; rw [h, map_zero] at hf; exact zero_ne_one hf
    refine isUnit_iff_exists_inv.2 ⟨⟨(f : Ω)⁻¹, h2 _ f.2 hf⟩, Subtype.ext ?_⟩
    show (f : Ω) * (f : Ω)⁻¹ = 1
    exact mul_inv_cancel₀ h0

theorem isLocalRing_of_le_one_of_inv_mem (R : Subalgebra k Ω) (h1 : ∀ f ∈ R, w f ≤ 1) (h2 : ∀ f ∈ R, w f = 1 → f⁻¹ ∈ R) :
    IsLocalRing R := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  rw [isUnit_iff_valuation_eq_one R h1 h2, isUnit_iff_valuation_eq_one R h1 h2]
  rcases lt_or_eq_of_le (h1 _ a.2) with h | h
  · right
    have : w (1 - (a : Ω)) = 1 := by
      rw [Valuation.map_sub_swap, ← map_one w] at *
      exact Valuation.map_sub_eq_of_lt_right w (by rwa [map_one] at h ⊢)
    simpa using this
  · exact Or.inl h

theorem mem_maximalIdeal_iff_valuation_lt_one (R : Subalgebra k Ω) (h1 : ∀ f ∈ R, w f ≤ 1) (h2 : ∀ f ∈ R, w f = 1 → f⁻¹ ∈ R)
    [IsLocalRing R] (f : R) : f ∈ IsLocalRing.maximalIdeal R ↔ w (f : Ω) < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_valuation_eq_one R h1 h2]
  exact ⟨fun h => lt_of_le_of_ne (h1 _ f.2) h, fun h => ne_of_lt h⟩

theorem le_height_of_chain {R : Type*} [CommRing R] (N : ℕ) (I : Fin (N + 1) → Ideal R)
    (hp : ∀ j, (I j).IsPrime) (hs : ∀ j : Fin N, I j.castSucc < I j.succ) (Q : Ideal R) [Q.IsPrime]
    (hQ : I (Fin.last N) ≤ Q) : (N : ℕ∞) ≤ Q.height := by
  let l : LTSeries (PrimeSpectrum R) :=
    { length := N, toFun := fun j => ⟨I j, hp j⟩, step := fun j => hs j }
  have := Order.length_le_height (p := l) (x := (⟨Q, inferInstance⟩ : PrimeSpectrum R)) hQ
  rw [show Q.height = _ from PrimeSpectrum.height_eq_orderHeight ⟨Q, inferInstance⟩]
  exact this

end Desingularization.SemistableReduction.Charts.RegularChartDimension
