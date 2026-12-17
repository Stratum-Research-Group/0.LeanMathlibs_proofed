import Desingularization.SemistableReduction.AbhyankarInequality.RootProductEstimates
open IntermediateField Polynomial
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.ImmediateExtensions.HenselizationClosure
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

section
variable (Cf : IntermediateField k Ω) [IsAlgClosed Cf] {T : Ω}

theorem not_mem_of_isTypeFourPoint (hT : IsTypeFourPoint w Cf T) : T ∉ Cf := fun h => by
  have h1 := HenselizationClosureDistance.infDist_le_valuation_sub w T Cf h
  rw [sub_self, map_zero] at h1
  exact absurd (lt_of_lt_of_le hT.1 h1) (lt_irrefl 0)

theorem infDist_lt_valuation_sub_of_isTypeFourPoint (hT : IsTypeFourPoint w Cf T) {τ : Ω} (hτ : τ ∈ Cf) : LocalMonomialization.infDist w T Cf < w (T - τ) :=
  lt_of_le_of_ne (HenselizationClosureDistance.infDist_le_valuation_sub w T Cf hτ) (hT.2 τ hτ).symm

theorem exists_radius_valuation_eval_sub_lt (hT : IsTypeFourPoint w Cf T) (G : Polynomial Ω) (hG0 : G ≠ 0) (hG : ∀ i, G.coeff i ∈ Cf) :
    ∃ s : ℝ≥0, LocalMonomialization.infDist w T Cf < s ∧
      ∀ c ∈ Cf, w (T - c) < s → w (G.eval c - G.eval T) < w (G.eval T) := by
  obtain ⟨G₀, rfl⟩ := exists_map_eq_of_coeff_mem Cf G hG
  have hG₀ : G₀ ≠ 0 := by rintro rfl; exact hG0 (Polynomial.map_zero _)
  obtain ⟨m, hm⟩ : ∃ m, m = G₀.roots.map (algebraMap Cf Ω) := ⟨_, rfl⟩
  have hmC : ∀ τ ∈ m, τ ∈ Cf := fun τ hτ => mem_of_mem_map_roots Cf (hm ▸ hτ)
  obtain ⟨s, hs, hsm⟩ := exists_lt_le_of_forall_lt (fun τ => w (T - τ)) _ m fun τ hτ => infDist_lt_valuation_sub_of_isTypeFourPoint Cf hT (hmC τ hτ)
  refine ⟨s, hs, fun c hc hcs => ?_⟩
  have hs0 : 0 < s := lt_of_le_of_lt zero_le hs
  simp only [eval_map_algebraMap, aeval_eq_leadingCoeff_mul_prod_roots Cf]
  rw [← hm]
  have hδ : w (T - c) / s < 1 := (div_lt_one hs0).2 hcs
  have hbound : ∀ τ ∈ m, w (T - c) ≤ w (T - c) / s * w (T - τ) := fun τ hτ => by
    calc w (T - c) = w (T - c) / s * s := by rw [div_mul_cancel₀ _ hs0.ne']
      _ ≤ w (T - c) / s * w (T - τ) := by gcongr; exact hsm τ hτ
  have hP := valuation_prod_sub_prod_le hδ.le T c m hbound
  have hne : (m.map fun τ => T - τ).prod ≠ 0 := by
    refine Multiset.prod_ne_zero ?_
    intro h0
    obtain ⟨τ, hτ, h0⟩ := Multiset.mem_map.1 h0
    exact not_mem_of_isTypeFourPoint Cf hT (by rw [sub_eq_zero.1 h0]; exact hmC τ hτ)
  have hL : 0 < w (algebraMap Cf Ω G₀.leadingCoeff) := by
    refine pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 ?_)
    rw [map_ne_zero_iff _ (algebraMap Cf Ω).injective]; exact leadingCoeff_ne_zero.2 hG₀
  have hPT : 0 < w (m.map fun τ => T - τ).prod := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hne)
  rw [← mul_sub, map_mul, map_mul, w.map_sub_swap]
  calc w (algebraMap Cf Ω G₀.leadingCoeff) * w ((m.map fun τ => T - τ).prod - (m.map fun τ => c - τ).prod)
      ≤ w (algebraMap Cf Ω G₀.leadingCoeff) * (w (T - c) / s * w (m.map fun τ => T - τ).prod) := by
        gcongr
    _ < w (algebraMap Cf Ω G₀.leadingCoeff) * w (m.map fun τ => T - τ).prod := by
        gcongr; exact mul_lt_of_lt_one_left hPT hδ

theorem exists_polynomial_approx_inv_sub {T τ c : Ω} (hτ : τ ∈ Cf) (hc : c ∈ Cf) (hcτ : w (T - c) < w (T - τ))
    {δ : ℝ≥0} (hδ : 0 < δ) : ∃ G₀ : Cf[X], w ((T - τ)⁻¹ - aeval T G₀) ≤ δ * w (T - τ)⁻¹ := by
  have hTτ : T - τ ≠ 0 := by
    intro h; rw [h, map_zero] at hcτ; exact absurd hcτ (not_lt_of_ge zero_le)
  have hwτc : w (τ - c) = w (τ - T) := w.map_eq_of_sub_lt (by
    rw [show τ - c - (τ - T) = T - c by ring, w.map_sub_swap τ T]; exact hcτ)
  have hτc : τ - c ≠ 0 := by
    intro h; rw [h, map_zero, w.map_sub_swap] at hwτc
    exact hTτ ((Valuation.zero_iff w).1 hwτc.symm)
  have hu : w ((T - c) / (τ - c)) < 1 := by
    rw [map_div₀, hwτc, w.map_sub_swap τ T]
    exact (div_lt_one (lt_of_le_of_lt zero_le hcτ)).2 hcτ
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ hu
  let e : Cf := ⟨(τ - c)⁻¹, Cf.inv_mem (Cf.sub_mem hτ hc)⟩
  let c' : Cf := ⟨c, hc⟩
  refine ⟨-Polynomial.C e * ∑ i ∈ Finset.range n, (Polynomial.C e * (X - Polynomial.C c')) ^ i, ?_⟩
  have haev : aeval T (-Polynomial.C e * ∑ i ∈ Finset.range n, (Polynomial.C e * (X - Polynomial.C c')) ^ i) =
      -(τ - c)⁻¹ * ∑ i ∈ Finset.range n, ((T - c) / (τ - c)) ^ i := by
    simp [e, c', div_eq_mul_inv, mul_comm]
  have hgeom := geom_sum_mul ((T - c) / (τ - c)) n
  have key : (T - τ)⁻¹ - -(τ - c)⁻¹ * ∑ i ∈ Finset.range n, ((T - c) / (τ - c)) ^ i =
      ((T - c) / (τ - c)) ^ n * (T - τ)⁻¹ := by
    have hS : ∑ i ∈ Finset.range n, ((T - c) / (τ - c)) ^ i =
        (((T - c) / (τ - c)) ^ n - 1) * (τ - c) / (T - τ) := by
      rw [eq_div_iff hTτ, ← hgeom]; field_simp; ring
    rw [hS]; field_simp; ring
  rw [haev, key, map_mul, map_pow]
  gcongr

end

end Desingularization.SemistableReduction.ImmediateExtensions.HenselizationClosure
