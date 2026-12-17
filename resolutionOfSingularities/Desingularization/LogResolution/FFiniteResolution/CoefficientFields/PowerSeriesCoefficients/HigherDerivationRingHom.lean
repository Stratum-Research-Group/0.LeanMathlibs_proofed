import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ValuationSummation
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.HasseDerivationChart
open scoped NNReal IntermediateField
universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.HigherDerivationExpansion
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ValuationSummation Finset

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem exists_hasSum_map_add_map_mul_of_higherDerivation (hΩ : ThickLocalUniformization.IsCompleteValuation w) {A : Type u} [CommRing A] (D : ℕ → A → Ω) (hb : ∀ i g, w (D i g) ≤ 1)
    (hadd : ∀ i f g, D i (f + g) = D i f + D i g)
    (hmul : ∀ j f g, D j (f * g) = ∑ i ∈ range (j + 1), D i f * D (j - i) g) {U : Ω} (hU : w U < 1) :
    ∃ τ : A → Ω, (∀ g, ValuationHasSum w (fun i => D i g * U ^ i) (τ g)) ∧ (∀ f g, τ (f + g) = τ f + τ g) ∧
      (∀ f g, τ (f * g) = τ f * τ g) ∧ ∀ g, w (τ g - D 0 g) ≤ w U := by
  have hterm : ∀ g : A, ∀ i, w (D i g * U ^ i) ≤ (w U) ^ i := by
    intro g i
    rw [w.map_mul, w.map_pow]
    exact mul_le_of_le_one_left zero_le (hb i g)
  have hex : ∀ g : A, ∃ s, ValuationHasSum w (fun i => D i g * U ^ i) s :=
    fun g => exists_valuationHasSum_of_le_geometric (b := fun i => D i g * U ^ i) (r := w U) w hΩ hU (hterm g)
  choose τ hτ using hex
  refine ⟨τ, hτ, fun f g => ?_, fun f g => ?_, fun g => ?_⟩
  · have e : (fun i => D i (f + g) * U ^ i) = fun i => D i f * U ^ i + D i g * U ^ i := by
      funext i; rw [hadd, add_mul]
    have h := hτ (f + g)
    rw [e] at h
    exact valuationHasSum_unique w h (valuationHasSum_add w (hτ f) (hτ g))
  · have e : (fun i => D i (f * g) * U ^ i) =
        fun j => ∑ i ∈ range (j + 1), (D i f * U ^ i) * (D (j - i) g * U ^ (j - i)) := by
      funext j
      rw [hmul, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have hp : U ^ j = U ^ i * U ^ (j - i) := by rw [← pow_add, Nat.add_sub_cancel' hij]
      rw [hp]; ring
    have h := hτ (f * g)
    rw [e] at h
    exact valuationHasSum_unique w h (valuationHasSum_cauchyProduct_mul (a := fun i => D i f * U ^ i)
      (b := fun i => D i g * U ^ i) (r := w U) w hU (hterm f) (hterm g) (hτ f) (hτ g))
  · have hg0 : ValuationHasSum w (fun i => if i = 0 then D 0 g else 0) (D 0 g) := by
      intro ε hε
      refine ⟨1, fun M hM => ?_⟩
      have h0M : 0 ∈ range M := Finset.mem_range.2 (by omega)
      rw [Finset.sum_ite_eq' (range M) 0 (fun _ => D 0 g), if_pos h0M, sub_self, map_zero]
      exact hε
    refine valuation_le_of_valuationHasSum w (valuationHasSum_sub w (hτ g) hg0) (fun i => ?_)
    by_cases hi : i = 0
    · subst hi
      simp
    · rw [if_neg hi, sub_zero]
      exact le_trans (hterm g i) (pow_le_of_le_one zero_le hU.le hi)

theorem exists_ringHom_of_map_add_of_map_mul (A : Subring Ω) (τ : A → Ω) (hadd : ∀ f g, τ (f + g) = τ f + τ g) (hmul : ∀ f g, τ (f * g) = τ f * τ g)
    {r : ℝ≥0} (hr : r < 1) (hsub : ∀ g, w (τ g - g) ≤ r) : ∃ T : A →+* Ω, ∀ g, T g = τ g := by
  have hzero : τ 0 = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    linear_combination -h
  have hone : τ 1 = 1 := by
    have h := hmul 1 1
    rw [mul_one] at h
    have hne : τ 1 ≠ 0 := by
      intro h'
      have h2 := hsub 1
      rw [h', zero_sub, Valuation.map_neg, Subring.coe_one, map_one] at h2
      exact absurd hr (not_lt.2 h2)
    exact mul_left_cancel₀ hne (by rw [mul_one]; exact h.symm)
  exact ⟨{ toFun := τ, map_one' := hone, map_mul' := hmul, map_zero' := hzero, map_add' := hadd }, fun _ => rfl⟩

theorem apply_eq_self_of_pSpansWithin {p : ℕ} [Fact p.Prime] [CharP Ω p] (A : Subring Ω) (hA1 : ∀ g ∈ A, w g ≤ 1) {n : ℕ} (t : Fin n → Ω)
    (ht : ∀ i, t i ∈ A) (hsp : PBasisAndFrobeniusFiniteness.PSpansWithin p (A : Set Ω) t) (T : A →+* Ω) (hfix : ∀ i, T ⟨t i, ht i⟩ = t i)
    {r : ℝ≥0} (hr : r < 1) (hsub : ∀ g, w (T g - g) ≤ r) : ∀ g, T g = g := by
  have hstep : ∀ m : ℕ, ∀ g : A, w (T g - g) ≤ r ^ (p ^ m) := by
    intro m
    induction m with
    | zero => intro g; simpa using hsub g
    | succ m ih =>
      intro g
      obtain ⟨B, hB, hg⟩ := hsp g g.2
      have hgR : g = ∑ I, (∏ i, (⟨t i, ht i⟩ : A) ^ (I i : ℕ)) * (⟨B I, hB I⟩ : A) ^ p := Subtype.ext (by
        rw [hg]; push_cast; rfl)
      have hTg : T g = ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p t I * (T ⟨B I, hB I⟩) ^ p := by
        rw [hgR, map_sum]
        refine Finset.sum_congr rfl (fun I _ => ?_)
        rw [map_mul, map_pow, map_prod]
        simp only [map_pow, hfix]
        rfl
      have hdiff : T g - g = ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p t I * (T ⟨B I, hB I⟩ - B I) ^ p := by
        rw [hTg]
        conv_lhs => rw [show (g : Ω) = _ from hg]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun I _ => ?_)
        rw [sub_pow_char, mul_sub]
      rw [hdiff]
      refine w.map_sum_le (fun I _ => ?_)
      rw [map_mul, map_pow]
      have hm : w (PBasisAndFrobeniusFiniteness.pMonomial p t I) ≤ 1 := by
        unfold PBasisAndFrobeniusFiniteness.pMonomial
        rw [map_prod]
        exact Finset.prod_le_one₀ (fun _ _ => zero_le) (fun i _ => by
          rw [map_pow]; exact pow_le_one₀ zero_le (hA1 _ (ht i)))
      have hb : w (T ⟨B I, hB I⟩ - B I) ^ p ≤ r ^ (p ^ (m + 1)) := by
        rw [pow_succ, pow_mul]
        exact pow_le_pow_left₀ zero_le (ih _) p
      exact (mul_le_of_le_one_left zero_le hm).trans hb
  intro g
  by_contra hne
  have hpos : 0 < w (T g - g) := by
    rw [pos_iff_ne_zero]; exact (Valuation.ne_zero_iff w).2 (sub_ne_zero.2 hne)
  obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one hpos hr
  have h2 : r ^ (p ^ N) ≤ r ^ N :=
    pow_le_pow_of_le_one zero_le hr.le (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  exact absurd (lt_of_le_of_lt ((hstep N g).trans h2) hN) (lt_irrefl _)
end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.HigherDerivationExpansion
