import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.ValuationClosure
open scoped NNReal
open IsLocalRing

namespace Desingularization.LogResolution.ThickLocalUniformization.ValuationClosure
open Desingularization.LogResolution.ThickLocalUniformization

universe u


section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {R S : Type u} [CommRing R] [IsLocalRing R] [CommRing S]
  (i : R →+* Ω) (j : S →+* Ω) (ι : R →+* S) {m : ℕ} (z : Fin m → R)

structure IsClosureCompletion : Prop where
  compl : IsCompleteValuation w
  inj : Function.Injective j
  comp : ∀ r, j (ι r) = i r
  range : ∀ x, x ∈ Set.range j ↔ x ∈ valuationClosure w (Set.range i)
  le1 : ∀ r, w (i r) ≤ 1
  max : ∀ r, r ∈ maximalIdeal R ↔ w (i r) < 1
  span : Ideal.span (Set.range z) = maximalIdeal R
  chart : ∀ N : ℕ, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ r, w (i r) < ε → r ∈ Ideal.span (Set.range z) ^ N

def paramIdeal : Ideal S := Ideal.span (Set.range (ι ∘ z))

variable {w i j ι z}

theorem IsClosureCompletion.le_one (h : IsClosureCompletion w i j ι z) (s : S) : w (j s) ≤ 1 :=
  le_one_of_mem_valuationClosure (by rintro _ ⟨r, rfl⟩; exact h.le1 r) ((h.range _).1 ⟨s, rfl⟩)

theorem IsClosureCompletion.mem_valuationClosure (h : IsClosureCompletion w i j ι z) (s : S) : j s ∈ valuationClosure w (Set.range i) := (h.range _).1 ⟨s, rfl⟩

theorem IsClosureCompletion.exists_sub_lt_one (h : IsClosureCompletion w i j ι z) (s : S) : ∃ r : R, w (j s - i r) < 1 := by
  obtain ⟨_, ⟨r, rfl⟩, hr⟩ := h.mem_valuationClosure s 1 one_pos
  exact ⟨r, hr⟩

theorem IsClosureCompletion.isUnit_of_eq_one (h : IsClosureCompletion w i j ι z) {r : R} (hr : w (i r) = 1) : IsUnit r := by
  by_contra hu
  have : r ∈ maximalIdeal R := (mem_maximalIdeal r).2 hu
  exact absurd ((h.max r).1 this) (by rw [hr]; exact lt_irrefl _)

theorem IsClosureCompletion.isUnit_iff (h : IsClosureCompletion w i j ι z) (s : S) : IsUnit s ↔ w (j s) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : w (j u) * w (j ↑u⁻¹) = 1 := by
      rw [← Valuation.map_mul, ← map_mul, Units.mul_inv, map_one, Valuation.map_one]
    have a1 := h.le_one u
    have a2 := h.le_one ↑u⁻¹
    by_contra hne
    have hlt : w (j u) < 1 := lt_of_le_of_ne a1 hne
    have : w (j u) * w (j ↑u⁻¹) < 1 :=
      calc w (j u) * w (j ↑u⁻¹) ≤ w (j u) * 1 := mul_le_mul_of_nonneg_left a2 (by positivity)
        _ < 1 := by rwa [mul_one]
    rw [h1] at this; exact lt_irrefl _ this
  · intro hs
    have hs0 : j s ≠ 0 := by intro h0; rw [h0, Valuation.map_zero] at hs; exact zero_ne_one hs
    have hinv : (j s)⁻¹ ∈ valuationClosure w (Set.range i) := by
      intro ε hε
      obtain ⟨_, ⟨r, rfl⟩, hr⟩ := h.mem_valuationClosure s (min ε 1) (lt_min hε one_pos)
      have hr1 : w (i r) = 1 := by
        have e : i r = j s - (j s - i r) := by ring
        rw [e, Valuation.map_sub_eq_of_lt_left]
        · exact hs
        · rw [hs]; exact lt_of_lt_of_le hr (min_le_right _ _)
      obtain ⟨u, rfl⟩ := h.isUnit_of_eq_one hr1
      refine ⟨i ↑u⁻¹, ⟨_, rfl⟩, ?_⟩
      have hiu : i ↑u⁻¹ = (i u)⁻¹ := by
        exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
      have hiu0 : i u ≠ 0 := by intro h0; rw [h0, Valuation.map_zero] at hr1; exact zero_ne_one hr1
      rw [hiu, inv_sub_inv hs0 hiu0, Valuation.map_div, Valuation.map_mul, hs, hr1, one_mul, div_one,
        Valuation.map_sub_swap]
      exact lt_of_lt_of_le hr (min_le_left _ _)
    obtain ⟨t, ht⟩ := (h.range _).2 hinv
    have e : s * t = 1 := h.inj (by rw [map_mul, ht, map_one, mul_inv_cancel₀ hs0])
    exact ⟨⟨s, t, e, by rw [mul_comm]; exact e⟩, rfl⟩

theorem IsClosureCompletion.mem_nonunits_iff (h : IsClosureCompletion w i j ι z) (s : S) : s ∈ nonunits S ↔ w (j s) < 1 := by
  rw [_root_.mem_nonunits_iff, h.isUnit_iff]
  exact ⟨fun hne => lt_of_le_of_ne (h.le_one s) hne, fun hlt heq => by rw [heq] at hlt; exact lt_irrefl _ hlt⟩

theorem IsClosureCompletion.isLocalRing (h : IsClosureCompletion w i j ι z) : IsLocalRing S := by
  have : Nontrivial S := ⟨⟨0, 1, fun h0 => by
    have := congrArg j h0; rw [map_zero, map_one] at this; exact zero_ne_one this⟩⟩
  refine IsLocalRing.of_nonunits_add fun a b ha hb => ?_
  rw [h.mem_nonunits_iff] at ha hb ⊢
  rw [map_add]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ha hb)

theorem IsClosureCompletion.mem_maximalIdeal_iff_lt_one (h : IsClosureCompletion w i j ι z) [IsLocalRing S] (s : S) : s ∈ maximalIdeal S ↔ w (j s) < 1 := by
  rw [mem_maximalIdeal, h.mem_nonunits_iff]

theorem IsClosureCompletion.generator_lt_one (h : IsClosureCompletion w i j ι z) (k : Fin m) : w (i (z k)) < 1 :=
  (h.max _).1 (h.span ▸ Ideal.subset_span ⟨k, rfl⟩)

end

end Desingularization.LogResolution.ThickLocalUniformization.ValuationClosure
