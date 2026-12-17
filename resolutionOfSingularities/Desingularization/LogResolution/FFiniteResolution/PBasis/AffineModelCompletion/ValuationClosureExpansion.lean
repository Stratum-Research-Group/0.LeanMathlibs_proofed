import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.CenterLocalization
import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.PBasisOfClosure
open scoped NNReal IntermediateField
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

universe u

section
variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0) {κ : Subfield Ω}
  (L : IntermediateField κ Ω)

theorem exists_sum_pMonomial_of_mem_valuationClosure (hcw : IsCompleteValuation w) (hth : IsThick p (Desingularization.restrict w L)) {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : ι → L) (hb : IsPBasis p t) (X Y : Set Ω)
    (hX : ∀ x ∈ X, ∃ c : (ι → Fin p) → Ω, (∀ I, c I ∈ Y ∧ c I ∈ L) ∧ x = ∑ I, pMonomial p (fun i => (t i : Ω)) I * c I ^ p)
    (f : Ω) (hf : f ∈ valuationClosure w X) :
    ∃ a : (ι → Fin p) → Ω, (∀ I, a I ∈ valuationClosure w Y) ∧ f = ∑ I, pMonomial p (fun i => (t i : Ω)) I * a I ^ p := by
  classical
  obtain ⟨c, hc, hcb⟩ := exists_pos_mul_valuation_pow_le_of_isThick w L hth t hb
  set ε : ℕ → ℝ≥0 := fun n => ((n : ℝ≥0) + 1)⁻¹ with hεdef
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  have hεmono : ∀ {n N : ℕ}, N ≤ n → ε n ≤ ε N := by
    intro n N h
    apply inv_anti₀ (by positivity)
    have : (N : ℝ≥0) ≤ n := by exact_mod_cast h
    gcongr
  choose F hF hfF using fun n => hf (ε n) (hε n)
  choose cX hcX using fun n => hX (F n) (hF n)
  let comp : ℕ → (ι → Fin p) → L := fun n I => ⟨cX n I, ((hcX n).1 I).2⟩
  have hcompY : ∀ n I, ((comp n I : L) : Ω) ∈ Y := fun n I => ((hcX n).1 I).1
  set T : (ι → Fin p) → Ω := fun I => pMonomial p (fun i => (t i : Ω)) I with hTdef
  have hFc : ∀ n, F n = ∑ I, T I * ((comp n I : L) : Ω) ^ p := fun n => (hcX n).2
  have hcau : ∀ I, ∀ η : ℝ≥0, 0 < η → ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      w (((comp m I : L) : Ω) - ((comp n I : L) : Ω)) < η := by
    intro I η hη
    obtain ⟨N, hN⟩ := exists_inv_add_one_lt (show 0 < c * η ^ p by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h1 := hcb (fun J => comp m J - comp n J) I
    have h2 : ∑ J, T J * (((comp m J - comp n J : L)) : Ω) ^ p = F m - F n := by
      rw [hFc m, hFc n, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro J _
      push_cast
      rw [sub_pow_char, mul_sub]
    rw [h2] at h1
    have h3 : w (F m - F n) < ε N := by
      have : F m - F n = (F m - f) + (f - F n) := by ring
      rw [this]
      refine w.map_add_lt ?_ ?_
      · rw [Valuation.map_sub_swap]; exact lt_of_lt_of_le (hfF m) (hεmono hm)
      · exact lt_of_lt_of_le (hfF n) (hεmono hn)
    have h4 : c * w (((comp m I - comp n I : L)) : Ω) ^ p < c * η ^ p :=
      lt_of_le_of_lt h1 (lt_trans h3 (hN N le_rfl))
    have h5 := lt_of_mul_lt_mul_left h4 zero_le
    push_cast at h5
    exact lt_of_pow_lt_pow_left₀ p zero_le h5
  choose a ha using fun I => hcw (fun n => ((comp n I : L) : Ω)) (hcau I)
  refine ⟨a, fun I ε' hε' => ?_, ?_⟩
  · obtain ⟨N, hN⟩ := ha I ε' hε'
    exact ⟨(comp N I : Ω), hcompY N I, by rw [Valuation.map_sub_swap]; exact hN N le_rfl⟩
  · rw [← sub_eq_zero]
    by_contra hne
    set η := w (f - ∑ I, T I * a I ^ p) with hηdef
    have hη : 0 < η := pos_iff_ne_zero.mpr ((map_ne_zero w).mpr hne)
    set B : ℝ≥0 := ∑ I, w (T I) + 1 with hBdef
    have hB : 0 < B := add_pos_of_nonneg_of_pos zero_le zero_lt_one
    set δ : ℝ≥0 := min (η / (2 * B)) 1 with hδdef
    have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
    have hev : ∀ᶠ n in Filter.atTop, ∀ I, w (((comp n I : L) : Ω) - a I) < δ := by
      rw [Filter.eventually_all]
      intro I
      obtain ⟨N, hN⟩ := ha I δ hδ
      exact Filter.eventually_atTop.mpr ⟨N, hN⟩
    obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp hev
    obtain ⟨N2, hN2⟩ := exists_inv_add_one_lt hη
    set n := max N1 N2
    have e1 : f - ∑ I, T I * a I ^ p = (f - F n) + ∑ I, T I * (((comp n I : L) : Ω) - a I) ^ p := by
      rw [hFc n]
      have e : ∀ I, (((comp n I : L) : Ω) - a I) ^ p = ((comp n I : L) : Ω) ^ p - a I ^ p :=
        fun I => sub_pow_char _ _
      simp_rw [e, mul_sub, Finset.sum_sub_distrib]
      ring
    have h1 : w (f - F n) < η := lt_trans (hfF n) (hN2 n (le_max_right _ _))
    have h2 := valuation_sum_mul_pow_le w T (fun I => ((comp n I : L) : Ω) - a I) δ (min_le_right _ _)
      (fun I => (hN1 n (le_max_left _ _) I).le)
    have h3 : (∑ I, w (T I)) * δ < η := by
      calc (∑ I, w (T I)) * δ ≤ B * δ := mul_le_mul_of_nonneg_right (by rw [hBdef]; exact le_self_add) zero_le
        _ ≤ B * (η / (2 * B)) := mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le
        _ = η / 2 := by field_simp
        _ < η := NNReal.half_lt_self hη.ne'
    have h4 : w (f - ∑ I, T I * a I ^ p) < η := by
      rw [e1]; exact w.map_add_lt h1 (lt_of_le_of_lt h2 h3)
    exact absurd h4 (lt_irrefl _)

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion
