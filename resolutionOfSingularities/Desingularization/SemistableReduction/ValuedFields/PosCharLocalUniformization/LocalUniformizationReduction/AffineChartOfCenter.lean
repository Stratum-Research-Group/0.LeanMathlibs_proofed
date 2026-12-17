import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationReduction.SeparableResidueChart
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.LocalUniformizationReduction
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

noncomputable def AffineChartOfValuationCenter {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) {s : ℕ} (W : Fin s → Ω) :
    Subalgebra (valuationRing C w) Ω :=
  Algebra.adjoin (valuationRing C w) (Set.range W)

noncomputable def BaseRing {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) {s : ℕ} (W : Fin s → Ω) (θ : Ω) :
    Subalgebra (valuationRing C w) Ω :=
  Algebra.adjoin (valuationRing C w) (Set.range W ∪ {θ})

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {C : Subfield Ω} {r s : ℕ}
  {x x' : Fin r → Ω} {W : Fin s → Ω} {θ : Ω} {π : C}

theorem adjoin_le_baseRing : AffineChartOfValuationCenter w C W ≤ BaseRing w C W θ := Algebra.adjoin_mono Set.subset_union_left

theorem baseRing_le_chartRing : BaseRing w C W θ ≤ BlowupChartRing w C π x' W θ := by
  refine Algebra.adjoin_le ?_
  rintro z (⟨l, rfl⟩ | hz)
  · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨l, rfl⟩))
  · exact Algebra.subset_adjoin (Or.inr hz)

theorem adjoin_le_extensionSubfield {f : Ω} (hf : f ∈ AffineChartOfValuationCenter w C W) : f ∈ InitialDivisor C x W := by
  induction hf using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨l, rfl⟩ := hz
    exact IntermediateField.subset_adjoin C _ (Or.inr ⟨l, rfl⟩)
  | algebraMap c => exact (InitialDivisor C x W).algebraMap_mem (c : C)
  | add a b _ _ ha hb => exact add_mem ha hb
  | mul a b _ _ ha hb => exact mul_mem ha hb

theorem exists_decomposition {g : Ω} (hg : g ∈ BlowupChartRing w C π x' W θ) : ∃ g0 ∈ BaseRing w C W θ, ∃ (b0 : Ω) (b : Fin r → Ω),
    b0 ∈ BlowupChartRing w C π x' W θ ∧ (∀ i, b i ∈ BlowupChartRing w C π x' W θ) ∧ g = g0 + b0 * chartCoordinate π x' + ∑ i, b i * x' i := by
  classical
  have hg' : g ∈ Algebra.adjoin (valuationRing C w) ({chartCoordinate π x'} ∪ Set.range x' ∪ Set.range W ∪ {θ} : Set Ω) := hg
  clear hg
  induction hg' using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with ((h | ⟨i, rfl⟩) | ⟨l, rfl⟩) | h
    · rw [Set.mem_singleton_iff] at h
      subst h
      exact ⟨0, zero_mem _, 1, 0, one_mem _, fun _ => zero_mem _, by simp⟩
    · refine ⟨0, zero_mem _, 0, fun j => if j = i then 1 else 0, zero_mem _,
        fun j => by show (if j = i then 1 else 0 : Ω) ∈ _; split_ifs <;> simp, ?_⟩
      simp
    · exact ⟨W l, Algebra.subset_adjoin (Or.inl ⟨l, rfl⟩), 0, 0, zero_mem _, fun _ => zero_mem _, by simp⟩
    · rw [Set.mem_singleton_iff] at h
      subst h
      exact ⟨z, Algebra.subset_adjoin (Or.inr rfl), 0, 0, zero_mem _, fun _ => zero_mem _, by simp⟩
  | algebraMap c => exact ⟨_, (BaseRing w C W θ).algebraMap_mem c, 0, 0, zero_mem _, fun _ => zero_mem _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨g0, hg0, b0, bb, hb0, hbb, rfl⟩ := ha
    obtain ⟨h0, hh0, c0, cc, hc0, hcc, rfl⟩ := hb
    refine ⟨g0 + h0, add_mem hg0 hh0, b0 + c0, bb + cc, add_mem hb0 hc0, fun i => add_mem (hbb i) (hcc i), ?_⟩
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  | mul a b ha' hb' ha hb =>
    obtain ⟨g0, hg0, b0, bb, hb0, hbb, rfl⟩ := ha
    obtain ⟨h0, hh0, c0, cc, hc0, hcc, rfl⟩ := hb
    have hg0' : g0 ∈ BlowupChartRing w C π x' W θ := baseRing_le_chartRing hg0
    refine ⟨g0 * h0, mul_mem hg0 hh0, b0 * (h0 + c0 * chartCoordinate π x' + ∑ i, cc i * x' i) + g0 * c0,
      fun i => bb i * (h0 + c0 * chartCoordinate π x' + ∑ i, cc i * x' i) + g0 * cc i,
      add_mem (mul_mem hb0 hb') (mul_mem hg0' hc0), fun i => add_mem (mul_mem (hbb i) hb') (mul_mem hg0' (hcc i)), ?_⟩
    have e1 : ∑ i, (bb i * (h0 + c0 * chartCoordinate π x' + ∑ i, cc i * x' i) + g0 * cc i) * x' i =
        (h0 + c0 * chartCoordinate π x' + ∑ i, cc i * x' i) * ∑ i, bb i * x' i + g0 * ∑ i, cc i * x' i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1]
    ring

theorem add_mem_fullChart {R : Set Ω} (hadd : ∀ a ∈ R, ∀ b ∈ R, a + b ∈ R)
    (hsm : ∀ c : C, w (algebraMap C Ω c) ≤ 1 → ∀ a ∈ R, algebraMap C Ω c * a ∈ R)
    {y₁ y₂ : Ω} (h₁ : LocalUniformizationGeneral w C R y₁) (h₂ : LocalUniformizationGeneral w C R y₂) : LocalUniformizationGeneral w C R (y₁ + y₂) := by
  obtain ⟨ϖ₁, hϖ₁, a₁, ha₁, rfl⟩ := h₁
  obtain ⟨ϖ₂, hϖ₂, a₂, ha₂, rfl⟩ := h₂
  rcases le_total (w (algebraMap C Ω ϖ₂)) (w (algebraMap C Ω ϖ₁)) with hle | hle
  · by_cases h0 : ϖ₁ = 0
    · subst h0
      have : ϖ₂ = 0 := by
        have h := hle
        rw [map_zero, map_zero] at h
        exact (map_eq_zero_iff _ (algebraMap C Ω).injective).1 ((Valuation.zero_iff w).1 (le_antisymm h zero_le))
      subst this
      exact ⟨0, by simp, a₁, ha₁, by simp⟩
    have h0' : algebraMap C Ω ϖ₁ ≠ 0 := (_root_.map_ne_zero _).2 h0
    refine ⟨ϖ₁, hϖ₁, a₁ + algebraMap C Ω (ϖ₂ / ϖ₁) * a₂, hadd _ ha₁ _ (hsm _ ?_ _ ha₂), ?_⟩
    · rw [map_div₀, map_div₀]
      exact div_le_one_of_le₀ hle zero_le
    · rw [map_div₀]; field_simp
  · by_cases h0 : ϖ₂ = 0
    · subst h0
      have : ϖ₁ = 0 := by
        have h := hle
        rw [map_zero, map_zero] at h
        exact (map_eq_zero_iff _ (algebraMap C Ω).injective).1 ((Valuation.zero_iff w).1 (le_antisymm h zero_le))
      subst this
      exact ⟨0, by simp, a₁, ha₁, by simp⟩
    have h0' : algebraMap C Ω ϖ₂ ≠ 0 := (_root_.map_ne_zero _).2 h0
    refine ⟨ϖ₂, hϖ₂, algebraMap C Ω (ϖ₁ / ϖ₂) * a₁ + a₂, hadd _ (hsm _ ?_ _ ha₁) _ ha₂, ?_⟩
    · rw [map_div₀, map_div₀]
      exact div_le_one_of_le₀ hle zero_le
    · rw [map_div₀]; field_simp

end

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {C : Subfield Ω} {r s : ℕ}
  {x : Fin r → Ω} {W : Fin s → Ω} {θ : Ω}

theorem gaussNorm_div (hsh : IsSemistableShape w C x W θ) {a : Ω} (ha : a ∈ AffineChartOfValuationCenter w C W) (ha1 : w a < 1) :
    ∃ ϖ : C, w (algebraMap C Ω ϖ) < 1 ∧ ∃ a' ∈ AffineChartOfValuationCenter w C W, a = algebraMap C Ω ϖ * a' := by
  classical
  rw [AffineChartOfValuationCenter, Algebra.adjoin_range_eq_range_aeval] at ha
  obtain ⟨q, rfl⟩ := ha
  by_cases hq : q = 0
  · subst hq
    exact ⟨0, by simp, 0, zero_mem _, by simp⟩
  obtain ⟨d, hd, hmax⟩ := q.support.exists_max_image (fun e => w (algebraMap C Ω (q.coeff e).1))
    (MvPolynomial.support_nonempty.2 hq)
  set ϖ : C := (q.coeff d).1 with hϖ
  have hϖ0 : ϖ ≠ 0 := fun h => (MvPolynomial.mem_support_iff.1 hd) (Subtype.ext h)
  have hle1 : ∀ e, w (algebraMap C Ω (q.coeff e).1) ≤ 1 := fun e => (Valuation.mem_integer_iff _ _).1 (q.coeff e).2
  have heval : evalWeight C W (MvPolynomial.map (valuationRing C w).subtype q) = MvPolynomial.aeval W q := by
    show MvPolynomial.eval₂ _ W (MvPolynomial.map _ q) = MvPolynomial.eval₂ _ W q
    rw [MvPolynomial.eval₂_map]
    rfl
  have hϖ1 : w (algebraMap C Ω ϖ) < 1 := by
    refine lt_of_le_of_ne (hle1 d) fun h1 => ?_
    have h := hsh.2.1 (MvPolynomial.map (valuationRing C w).subtype q)
      (fun e => by rw [MvPolynomial.coeff_map]; exact hle1 e) ⟨d, by rw [MvPolynomial.coeff_map]; exact h1⟩
    rw [heval] at h
    exact absurd ha1 (not_lt.2 h.ge)
  have hϖ' : algebraMap C Ω ϖ ≠ 0 := (_root_.map_ne_zero _).2 hϖ0
  have hc : ∀ e ∈ q.support, (w.comap (algebraMap C Ω)) ((q.coeff e).1 / ϖ) ≤ 1 := fun e he => by
    show w (algebraMap C Ω ((q.coeff e).1 / ϖ)) ≤ 1
    rw [map_div₀, map_div₀]
    exact div_le_one_of_le₀ (hmax e he) zero_le
  refine ⟨ϖ, hϖ1, ∑ e ∈ q.support.attach,
    algebraMap (valuationRing C w) Ω ⟨(q.coeff e.1).1 / ϖ, (Valuation.mem_integer_iff _ _).2 (hc e.1 e.2)⟩ *
      ∏ l, W l ^ e.1 l, sum_mem fun e _ => mul_mem ((AffineChartOfValuationCenter w C W).algebraMap_mem _)
        (prod_mem fun l _ => pow_mem (Algebra.subset_adjoin (Set.mem_range_self l)) _), ?_⟩
  change MvPolynomial.aeval W q = _
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
  rw [← Finset.sum_attach]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [algebraMap_mem_integers, algebraMap_mem_integers]
  simp only [map_div₀]
  field_simp

end

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.LocalUniformizationReduction
