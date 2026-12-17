import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Mathlib
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.WeightedGaussValuation
open MvPolynomial

variable {C : Type u} [Field C] {σ : Type*}

noncomputable def weightedGaussNorm (vC : Valuation C ℝ≥0) (wt : (σ →₀ ℕ) → ℝ≥0) (f : MvPolynomial σ C) : ℝ≥0 :=
  f.support.sup fun a => vC (f.coeff a) * wt a

variable (vC : Valuation C ℝ≥0) (wt : (σ →₀ ℕ) → ℝ≥0)

theorem le_weightedGaussNorm (f : MvPolynomial σ C) (a : σ →₀ ℕ) : vC (f.coeff a) * wt a ≤ weightedGaussNorm vC wt f := by
  by_cases h : a ∈ f.support
  · exact Finset.le_sup (f := fun a => vC (f.coeff a) * wt a) h
  · rw [notMem_support_iff.mp h]
    simp

theorem weightedGaussNorm_le_iff (f : MvPolynomial σ C) (t : ℝ≥0) :
    weightedGaussNorm vC wt f ≤ t ↔ ∀ a, vC (f.coeff a) * wt a ≤ t :=
  ⟨fun h a => (le_weightedGaussNorm vC wt f a).trans h, fun h => Finset.sup_le fun a _ => h a⟩

theorem exists_mem_support_weightedGaussNorm_eq (f : MvPolynomial σ C) (hf : f ≠ 0) :
    ∃ a ∈ f.support, weightedGaussNorm vC wt f = vC (f.coeff a) * wt a :=
  Finset.exists_mem_eq_sup _ (by rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]; exact hf) _

theorem weightedGaussNorm_ne_zero (hw0 : ∀ a, wt a ≠ 0) (f : MvPolynomial σ C) (hf : f ≠ 0) : weightedGaussNorm vC wt f ≠ 0 := by
  obtain ⟨a, ha, he⟩ := exists_mem_support_weightedGaussNorm_eq vC wt f hf
  rw [he]
  exact mul_ne_zero ((vC.ne_zero_iff).mpr (mem_support_iff.mp ha)) (hw0 a)

theorem weightedGaussNorm_zero : weightedGaussNorm vC wt (0 : MvPolynomial σ C) = 0 := by simp [weightedGaussNorm]

theorem weightedGaussNorm_add_le_max (f g : MvPolynomial σ C) : weightedGaussNorm vC wt (f + g) ≤ max (weightedGaussNorm vC wt f) (weightedGaussNorm vC wt g) := by
  rw [weightedGaussNorm_le_iff]
  intro a
  rw [MvPolynomial.coeff_add_apply]
  calc vC (f.coeff a + g.coeff a) * wt a ≤ max (vC (f.coeff a)) (vC (g.coeff a)) * wt a :=
        mul_le_mul_of_nonneg_right (vC.map_add _ _) (by positivity)
    _ = max (vC (f.coeff a) * wt a) (vC (g.coeff a) * wt a) := max_mul_of_nonneg _ _ (by positivity)
    _ ≤ _ := max_le_max (le_weightedGaussNorm vC wt f a) (le_weightedGaussNorm vC wt g a)

variable {vC wt}

theorem weightedGaussNorm_mul_le (hw0 : ∀ a, wt a ≠ 0) (hwt : ∀ a b, wt (a + b) = wt a * wt b) (f g : MvPolynomial σ C) :
    weightedGaussNorm vC wt (f * g) ≤ weightedGaussNorm vC wt f * weightedGaussNorm vC wt g := by
  classical
  rw [weightedGaussNorm_le_iff]
  intro a
  rw [coeff_mul, ← le_div_iff₀ (pos_iff_ne_zero.mpr (hw0 a))]
  refine vC.map_sum_le fun p hp => ?_
  rw [le_div_iff₀ (pos_iff_ne_zero.mpr (hw0 a)), ← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, hwt, map_mul,
    mul_mul_mul_comm]
  exact mul_le_mul' (le_weightedGaussNorm vC wt f _) (le_weightedGaussNorm vC wt g _)

theorem exists_toLex_max_weightedGaussNorm_eq (hw0 : ∀ a, wt a ≠ 0) [LinearOrder σ] (f : MvPolynomial σ C) (hf : f ≠ 0) :
    ∃ m, vC (f.coeff m) * wt m = weightedGaussNorm vC wt f ∧
      ∀ a, toLex m < toLex a → vC (f.coeff a) * wt a < weightedGaussNorm vC wt f := by
  classical
  obtain ⟨a₀, ha₀, he₀⟩ := exists_mem_support_weightedGaussNorm_eq vC wt f hf
  have hne : (f.support.filter fun a => vC (f.coeff a) * wt a = weightedGaussNorm vC wt f).Nonempty :=
    ⟨a₀, Finset.mem_filter.mpr ⟨ha₀, he₀.symm⟩⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ toLex hne
  refine ⟨m, (Finset.mem_filter.mp hm).2, fun a ha => lt_of_le_of_ne (le_weightedGaussNorm vC wt f a) fun h => ?_⟩
  have hc : f.coeff a ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul] at h
    exact weightedGaussNorm_ne_zero vC wt hw0 f hf h.symm
  exact absurd (hmax a (Finset.mem_filter.mpr ⟨mem_support_iff.mpr hc, h⟩)) (not_le.mpr ha)

theorem mul_weightedGaussNorm_le_weightedGaussNorm_mul (hw0 : ∀ a, wt a ≠ 0) (hwt : ∀ a b, wt (a + b) = wt a * wt b) (f g : MvPolynomial σ C) :
    weightedGaussNorm vC wt f * weightedGaussNorm vC wt g ≤ weightedGaussNorm vC wt (f * g) := by
  classical
  by_cases hf : f = 0
  · simp [hf, weightedGaussNorm_zero]
  by_cases hg : g = 0
  · simp [hg, weightedGaussNorm_zero]
  let _ : LinearOrder σ := IsWellOrder.linearOrder (WellOrderingRel (α := σ))
  obtain ⟨m, hm, hmt⟩ := exists_toLex_max_weightedGaussNorm_eq hw0 f hf
  obtain ⟨n, hn, hnt⟩ := exists_toLex_max_weightedGaussNorm_eq hw0 g hg
  have hF := pos_iff_ne_zero.mpr (weightedGaussNorm_ne_zero vC wt hw0 f hf)
  have hG := pos_iff_ne_zero.mpr (weightedGaussNorm_ne_zero vC wt hw0 g hg)
  have hW := pos_iff_ne_zero.mpr (hw0 (m + n))
  have hmem : (m, n) ∈ Finset.HasAntidiagonal.antidiagonal (m + n) :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  have hValCoeffMul : vC (f.coeff m * g.coeff n) = weightedGaussNorm vC wt f * weightedGaussNorm vC wt g / wt (m + n) := by
    rw [eq_div_iff hW.ne', hwt, map_mul, mul_mul_mul_comm, hm, hn]
  have hrest : vC (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (m + n)).erase (m, n),
      f.coeff p.1 * g.coeff p.2) < weightedGaussNorm vC wt f * weightedGaussNorm vC wt g / wt (m + n) := by
    refine vC.map_sum_lt (div_pos (mul_pos hF hG) hW).ne' fun p hp => ?_
    obtain ⟨hpne, hp⟩ := Finset.mem_erase.mp hp
    have hps := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [lt_div_iff₀ hW, ← hps, hwt, map_mul, mul_mul_mul_comm]
    rcases lt_trichotomy (toLex p.1) (toLex m) with h | h | h
    · have h2 : toLex n < toLex p.2 := by
        by_contra h2
        have := add_lt_add_of_lt_of_le h (not_lt.mp h2)
        rw [← toLex_add, ← toLex_add, hps] at this
        exact lt_irrefl _ this
      calc _ ≤ weightedGaussNorm vC wt f * (vC (g.coeff p.2) * wt p.2) :=
            mul_le_mul_of_nonneg_right (le_weightedGaussNorm vC wt f _) (by positivity)
        _ < _ := mul_lt_mul_of_pos_left (hnt _ h2) hF
    · have h1 : p.1 = m := toLex.injective h
      have h2 : p.2 = n := by
        have := hps
        rw [h1] at this
        exact add_left_cancel this
      exact absurd (Prod.ext h1 h2) hpne
    · calc _ ≤ vC (f.coeff p.1) * wt p.1 * weightedGaussNorm vC wt g :=
            mul_le_mul_of_nonneg_left (le_weightedGaussNorm vC wt g _) (by positivity)
        _ < _ := mul_lt_mul_of_pos_right (hmt _ h) hG
  have hc : vC ((f * g).coeff (m + n)) = weightedGaussNorm vC wt f * weightedGaussNorm vC wt g / wt (m + n) := by
    rw [coeff_mul, ← Finset.add_sum_erase _ _ hmem, ← hValCoeffMul]
    exact vC.map_add_eq_of_lt_left (hValCoeffMul ▸ hrest)
  have := le_weightedGaussNorm vC wt (f * g) (m + n)
  rwa [hc, div_mul_cancel₀ _ hW.ne'] at this

theorem weight_zero_eq_one_of_map_add_eq_mul (hw0 : ∀ a, wt a ≠ 0) (hwt : ∀ a b, wt (a + b) = wt a * wt b) :
    wt (0 : σ →₀ ℕ) = 1 := by
  have h := hwt 0 0
  rw [add_zero] at h
  exact (mul_eq_left₀ (hw0 0)).mp h.symm

noncomputable def weightedGaussValuation (vC : Valuation C ℝ≥0) (wt : (σ →₀ ℕ) → ℝ≥0) (hw0 : ∀ a, wt a ≠ 0)
    (hwt : ∀ a b, wt (a + b) = wt a * wt b) : Valuation (MvPolynomial σ C) ℝ≥0 where
  toFun := weightedGaussNorm vC wt
  map_zero' := weightedGaussNorm_zero vC wt
  map_one' := by
    classical
    refine le_antisymm ((weightedGaussNorm_le_iff vC wt _ _).mpr fun a => ?_) ?_
    · rw [coeff_one]
      split_ifs with h
      · subst h; simp [weight_zero_eq_one_of_map_add_eq_mul hw0 hwt]
      · simp
    · have := le_weightedGaussNorm vC wt (1 : MvPolynomial σ C) 0
      rwa [coeff_zero_one, map_one, one_mul, weight_zero_eq_one_of_map_add_eq_mul hw0 hwt] at this
  map_mul' f g := le_antisymm (weightedGaussNorm_mul_le hw0 hwt f g) (mul_weightedGaussNorm_le_weightedGaussNorm_mul hw0 hwt f g)
  map_add_le_max' := weightedGaussNorm_add_le_max vC wt

theorem weightedGaussValuation_apply (hw0 : ∀ a, wt a ≠ 0) (hwt : ∀ a b, wt (a + b) = wt a * wt b) (f : MvPolynomial σ C) :
    weightedGaussValuation vC wt hw0 hwt f = weightedGaussNorm vC wt f := rfl

noncomputable def monomialWeight (ρ : σ → ℝ≥0) (a : σ →₀ ℕ) : ℝ≥0 := a.prod fun i e => ρ i ^ e

theorem monomialWeight_ne_zero (ρ : σ → ℝ≥0) (hρ : ∀ i, ρ i ≠ 0) (a : σ →₀ ℕ) : monomialWeight ρ a ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hρ i)

theorem monomialWeight_add (ρ : σ → ℝ≥0) (a b : σ →₀ ℕ) : monomialWeight ρ (a + b) = monomialWeight ρ a * monomialWeight ρ b :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _

end Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.WeightedGaussValuation
