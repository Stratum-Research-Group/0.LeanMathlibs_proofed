import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.MatchedRingHomExtension
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.TeichmullerNormDefs
import Desingularization.SemistableReduction.ResidueCharP.IsometricEmbeddings.CoefficientCalculus

open scoped NNReal
open Polynomial

namespace Desingularization.SemistableReduction.LevelIdeals.IsometricHahnEmbedding
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
namespace LeadingTerms
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.MatchedPairs

universe u

variable {kF κ : Type u} [Field kF] [Field κ]
  (D : ValuedFieldWithResidue kF) (s : D.ValueSection) (ι : kF →+* κ)

theorem norm_eq_exp_neg_order {y : RealHahnSeriesField κ} (hy : y ≠ 0) : ‖y‖ = Real.exp (-y.order) := by
  rw [RealHahnSeriesField.norm_def, if_neg hy]

theorem nnnorm_eq_valuation_of_leadingTermsMatch {x : D.F} {y : RealHahnSeriesField κ} (hm : LeadingTermsMatch D s ι x y) : ‖y‖₊ = D.v x := by
  rcases hm with ⟨rfl, rfl⟩ | ⟨hy, hv, -⟩
  · simp
  · apply NNReal.coe_injective
    rw [coe_nnnorm, norm_eq_exp_neg_order hy, hv]

theorem leadingTermsMatch_mul (hMulOrderLeadingCoeff : ∀ y y' : RealHahnSeriesField κ, y ≠ 0 → y' ≠ 0 → y * y' ≠ 0 ∧ (y * y').order = y.order + y'.order ∧ leadingCoeff (y * y') = leadingCoeff y * leadingCoeff y')
    {x x' : D.F} {y y' : RealHahnSeriesField κ} (hm : LeadingTermsMatch D s ι x y) (hm' : LeadingTermsMatch D s ι x' y') : LeadingTermsMatch D s ι (x * x') (y * y') := by
  rcases hm with ⟨rfl, rfl⟩ | ⟨hy, hv, u, hu, hl⟩
  · exact Or.inl ⟨zero_mul _, zero_mul _⟩
  rcases hm' with ⟨rfl, rfl⟩ | ⟨hy', hv', u', hu', hl'⟩
  · exact Or.inl ⟨mul_zero _, mul_zero _⟩
  obtain ⟨h1, h2, h3⟩ := hMulOrderLeadingCoeff y y' hy hy'
  refine Or.inr ⟨h1, ?_, u * u', ?_, ?_⟩
  · rw [map_mul, NNReal.coe_mul, hv, hv', ← Real.exp_add, h2]
    congr 1; ring
  · rw [h2, s.s_add _ _ ⟨x, hv⟩ ⟨x', hv'⟩, ← hu, ← hu']
    push_cast
    ring
  · rw [map_mul, map_mul, hl, hl', h3]

theorem exists_mem_restrictedSeries_leadingTermsMatch (h0 : (0 : RealHahnSeriesField κ) = zeroSeries) (G : AddSubgroup ℝ) (A : Subfield κ) (hval : ∀ g, D.IsValue g → g ∈ G) (hιA : ∀ a, ι a ∈ A)
    (x : D.F) : ∃ y : RealHahnSeriesField κ, y ∈ restrictedSeries G A.toSubring ∧ LeadingTermsMatch D s ι x y := by
  by_cases hx : x = 0
  · refine ⟨0, ?_, Or.inl ⟨hx, rfl⟩⟩
    intro g
    rw [h0, coeff_zeroSeries]
    exact ⟨A.zero_mem, fun h => absurd rfl h⟩
  have hvx : 0 < ((D.v x : ℝ≥0) : ℝ) := by
    have : D.v x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
    exact_mod_cast pos_iff_ne_zero.2 this
  set g : ℝ := -Real.log ((D.v x : ℝ≥0) : ℝ) with hg
  have hxg : ((D.v x : ℝ≥0) : ℝ) = Real.exp (-g) := by rw [hg, neg_neg, Real.exp_log hvx]
  have hV : D.IsValue g := ⟨x, hxg⟩
  have hvt : D.v (s.s g) = D.v x := NNReal.coe_injective (by rw [s.s_val g hV, hxg])
  have ht : s.s g ≠ 0 := by
    rw [← Valuation.ne_zero_iff D.v, hvt]; exact (Valuation.ne_zero_iff _).2 hx
  have hvu : D.v (x / s.s g) = 1 := by
    rw [map_div₀, hvt, div_self ((Valuation.ne_zero_iff _).2 hx)]
  let u : D.v.integer := ⟨x / s.s g, by rw [Valuation.mem_integer_iff, hvu]⟩
  have hρ : D.ρ u ≠ 0 := fun h => by
    have := (D.ρ_ker u).1 h
    rw [show ((u : D.F)) = x / s.s g from rfl, hvu] at this
    exact lt_irrefl _ this
  have ha : ι (D.ρ u) ≠ 0 := (map_ne_zero ι).2 hρ
  have hord : (single g (ι (D.ρ u)) : RealHahnSeriesField κ).order = g := HahnSeries.order_single ha
  refine ⟨single g (ι (D.ρ u)), ?_, Or.inr ⟨?_, ?_, u, ?_, ?_⟩⟩
  · intro h
    by_cases hh : h = g
    · subst hh
      rw [coeff_single_same]
      exact ⟨hιA _, fun _ => hval _ hV⟩
    · rw [coeff_single_of_ne hh]
      exact ⟨A.zero_mem, fun h => absurd rfl h⟩
  · intro h
    have := congrArg (fun z : RealHahnSeriesField κ => z.coeff g) h
    simp only [coeff_single_same] at this
    rw [h0, coeff_zeroSeries] at this
    exact ha this
  · rw [hord, hxg]
  · rw [hord]
    exact div_mul_cancel₀ _ ht
  · change _ = (single g (ι (D.ρ u)) : RealHahnSeriesField κ).coeff _
    rw [hord, coeff_single_same]

theorem agreeAtLevel_leadingTermsMatch_iff (h0 : (0 : RealHahnSeriesField κ) = zeroSeries) (hlt : ∀ (y : RealHahnSeriesField κ) (g : ℝ), ‖y‖ < Real.exp (-g) ↔ ∀ h ≤ g, y.coeff h = 0)
    (r : ℝ≥0) (g : ℝ) (hr : (r : ℝ) = Real.exp (-g)) (hV : D.IsValue g) (x : D.F) (y : RealHahnSeriesField κ) :
    AgreeAtLevel D.v (LeadingTermsMatch D s ι) r x y ↔ (∀ h < g, y.coeff h = 0) ∧ ∃ u : D.v.integer, (u : D.F) * s.s g = x ∧ ι (D.ρ u) = y.coeff g := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact (Real.exp_pos (-g)).ne (by simpa using hr)
  have hvt : D.v (s.s g) = r := NNReal.coe_injective (by rw [s.s_val g hV, hr])
  have ht : s.s g ≠ 0 := by
    rw [← Valuation.ne_zero_iff D.v, hvt]; exact hr0
  have hny : ‖y‖₊ < r ↔ ∀ h ≤ g, y.coeff h = 0 := by
    rw [← hlt, ← hr, ← coe_nnnorm, NNReal.coe_lt_coe]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have h3 := hny.1 h2
      have hvu : D.v (x / s.s g) < 1 := by
        rw [map_div₀, hvt]
        exact (div_lt_one (pos_iff_ne_zero.2 hr0)).2 h1
      refine ⟨fun h hh => h3 h hh.le, ⟨x / s.s g, by rw [Valuation.mem_integer_iff]; exact hvu.le⟩, div_mul_cancel₀ _ ht, ?_⟩
      rw [h3 g le_rfl, (D.ρ_ker _).2 hvu, map_zero]
    · rcases h2 with ⟨rfl, -⟩ | ⟨hy, hv, u, hu, hl⟩
      · exact absurd (by simpa using h1.symm) hr0
      · have hg : y.order = g := by
          rw [h1, hr] at hv
          have := Real.exp_injective hv
          linarith
        rw [hg] at hu
        refine ⟨fun h hh => coeff_eq_zero_of_lt_order (hg ▸ hh), u, hu, ?_⟩
        rw [hl, ← hg]; rfl
  · rintro ⟨hlow, u, hu, hl⟩
    by_cases hρ : D.ρ u = 0
    · left
      have hvu := (D.ρ_ker u).1 hρ
      refine ⟨?_, hny.2 fun h hh => ?_⟩
      · rw [← hu, map_mul, hvt]
        calc D.v (u : D.F) * r < 1 * r := by
              exact mul_lt_mul_of_pos_right hvu (pos_iff_ne_zero.2 hr0)
          _ = r := one_mul r
      · rcases hh.lt_or_eq with h1 | h1
        · exact hlow h h1
        · rw [h1, ← hl, hρ, map_zero]
    · right
      have hvu : D.v (u : D.F) = 1 := le_antisymm ((Valuation.mem_integer_iff _ _).1 u.2) (not_lt.1 fun h => hρ ((D.ρ_ker u).2 h))
      have hvx : D.v x = r := by rw [← hu, map_mul, hvt, hvu, one_mul]
      have hc : y.coeff g ≠ 0 := by rw [← hl]; exact (map_ne_zero ι).2 hρ
      have hy : y ≠ 0 := by
        rintro rfl
        rw [h0, coeff_zeroSeries] at hc
        exact hc rfl
      have hg : y.order = g := by
        refine le_antisymm (order_le_of_coeff_ne_zero hc) (not_lt.1 fun h => ?_)
        exact coeff_order_ne_zero (h0 ▸ hy) (hlow _ h)
      refine ⟨hvx, Or.inr ⟨hy, by rw [hvx, hr, hg], u, by rw [hg]; exact hu, ?_⟩⟩
      rw [hl, ← hg]; rfl

theorem agreeAtLevel_add [IsUltrametricDist (RealHahnSeriesField κ)] (h0 : (0 : RealHahnSeriesField κ) = zeroSeries)
    (hlt : ∀ (y : RealHahnSeriesField κ) (g : ℝ), ‖y‖ < Real.exp (-g) ↔ ∀ h ≤ g, y.coeff h = 0)
    (hadd : ∀ (y y' : RealHahnSeriesField κ) (g : ℝ), (∀ h < g, y.coeff h = 0) → (∀ h < g, y'.coeff h = 0) →
      (∀ h < g, (y + y').coeff h = 0) ∧ (y + y').coeff g = y.coeff g + y'.coeff g)
    (r : ℝ≥0) (x : D.F) (y : RealHahnSeriesField κ) (x' : D.F) (y' : RealHahnSeriesField κ)
    (h1 : AgreeAtLevel D.v (LeadingTermsMatch D s ι) r x y) (h2 : AgreeAtLevel D.v (LeadingTermsMatch D s ι) r x' y') : AgreeAtLevel D.v (LeadingTermsMatch D s ι) r (x + x') (y + y') := by
  by_cases hr0 : r = 0
  · subst hr0
    have hz : ∀ (x : D.F) (y : RealHahnSeriesField κ), AgreeAtLevel D.v (LeadingTermsMatch D s ι) 0 x y → x = 0 ∧ y = 0 := by
      rintro x y (⟨h, -⟩ | ⟨h, hm⟩)
      · exact absurd h (not_lt.2 zero_le)
      · have hn := nnnorm_eq_valuation_of_leadingTermsMatch D s ι hm
        rw [h] at hn
        exact ⟨(Valuation.zero_iff _).1 h, by simpa using hn⟩
    obtain ⟨rfl, rfl⟩ := hz _ _ h1
    obtain ⟨rfl, rfl⟩ := hz _ _ h2
    exact Or.inr ⟨by simp, Or.inl ⟨by simp, by simp⟩⟩
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast pos_iff_ne_zero.2 hr0
  set g : ℝ := -Real.log (r : ℝ) with hg
  have hr : (r : ℝ) = Real.exp (-g) := by rw [hg, neg_neg, Real.exp_log hrpos]
  by_cases hV : D.IsValue g
  · rw [agreeAtLevel_leadingTermsMatch_iff D s ι h0 hlt r g hr hV] at h1 h2 ⊢
    obtain ⟨l1, u, hu, hl⟩ := h1
    obtain ⟨l2, u', hu', hl'⟩ := h2
    obtain ⟨l3, hc⟩ := hadd y y' g l1 l2
    refine ⟨l3, u + u', ?_, ?_⟩
    · rw [← hu, ← hu']; push_cast; ring
    · rw [map_add, map_add, hl, hl', hc]
  · have hno : ∀ (x : D.F) (y : RealHahnSeriesField κ), AgreeAtLevel D.v (LeadingTermsMatch D s ι) r x y → D.v x < r ∧ ‖y‖₊ < r := by
      rintro x y (h | ⟨h, -⟩)
      · exact h
      · exact absurd ⟨x, by rw [h, hr]⟩ hV
    obtain ⟨a1, a2⟩ := hno _ _ h1
    obtain ⟨b1, b2⟩ := hno _ _ h2
    exact Or.inl ⟨lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt a1 b1), lt_of_le_of_lt (nnnorm_add_le_max _ _) (max_lt a2 b2)⟩

end LeadingTerms
end Desingularization.SemistableReduction.LevelIdeals.IsometricHahnEmbedding
