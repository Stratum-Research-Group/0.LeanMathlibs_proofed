import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.SeriesField
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.SeriesFields
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {N : Type u} [NormedField N] [IsUltrametricDist N]
  {p : ℕ} [hp : Fact p.Prime] [CharP N p]

noncomputable def maximalIdeal (J : σ → Fin p) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => (J m : ℕ)

lemma mulShift_apply (J : σ → Fin p) (m : σ) : maximalIdeal J m = J m := by simp [maximalIdeal]

lemma pow_charP_eq (g : MvPowerSeries σ N) :
    g ^ p = map (frobenius N p) (expand p hp.out.ne_zero g) := by
  haveI : ExpChar N p := ExpChar.prime hp.out
  exact (map_frobenius_expand p _).symm

lemma coeff_pow_smul (g : MvPowerSeries σ N) (K' : σ →₀ ℕ) : coeff (p • K') (g ^ p) = coeff K' g ^ p := by
  rw [pow_charP_eq, coeff_map, coeff_expand_smul, frobenius_def]

lemma coeff_pow_eq_zero_of_not_dvd (g : MvPowerSeries σ N) {K : σ →₀ ℕ} {m : σ} (h : ¬ p ∣ K m) :
    coeff K (g ^ p) = 0 := by
  rw [pow_charP_eq, coeff_map, coeff_expand_of_not_dvd _ _ _ h, map_zero]

lemma le_of_digits_nat {a b c : ℕ} (ha : a < p) (hb : b < p) (hle : a ≤ b + p * c) (hd : p ∣ b + p * c - a) :
    a = b := by
  obtain ⟨e, he⟩ := hd
  have h1 : b + p * c = a + p * e := by omega
  have h2 := congrArg (· % p) h1
  simp only [Nat.add_mul_mod_self_left] at h2
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, eq_comm] at h2

lemma coeff_monomial_mul_pow (J J' : σ → Fin p) (K' : σ →₀ ℕ) (g : MvPowerSeries σ N) :
    coeff (maximalIdeal J' + p • K') (MvPowerSeries.monomial (maximalIdeal J) (1 : N) * g ^ p) = if J = J' then coeff K' g ^ p else 0 := by
  classical
  rw [coeff_monomial_mul]
  by_cases hJ : J = J'
  · subst hJ
    rw [if_pos le_self_add, if_pos rfl, add_tsub_cancel_left, one_mul, coeff_pow_smul]
  · rw [if_neg hJ]
    split_ifs with hle
    · obtain ⟨m, hm⟩ := Function.ne_iff.1 hJ
      rw [coeff_pow_eq_zero_of_not_dvd (m := m), mul_zero]
      intro hd
      apply hm
      have hle' := hle m
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mulShift_apply] at hle'
      simp only [Finsupp.coe_tsub, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, mulShift_apply] at hd
      exact Fin.ext (le_of_digits_nat (J m).2 (J' m).2 hle' hd)
    · rfl

def digit (K : σ →₀ ℕ) : σ → Fin p := fun m => ⟨K m % p, Nat.mod_lt _ hp.out.pos⟩

noncomputable def quotient (K : σ →₀ ℕ) : σ →₀ ℕ := Finsupp.mapRange (· / p) (Nat.zero_div p) K

lemma digits_div (K : σ →₀ ℕ) : maximalIdeal (digit (p := p) K) + p • quotient (p := p) K = K := by
  ext m
  simp [mulShift_apply, digit, quotient, Nat.mod_add_div]

end

section
variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {N : Type u}
  [NormedField N] [IsUltrametricDist N] {p : ℕ} [hp : Fact p.Prime] [CharP N p]

def unitMonomial (u : τ → N) (I : τ → Fin p) : N := ∏ i, u i ^ (I i : ℕ)

noncomputable def seriesSupport (u : τ → N) (f : (τ → Fin p) → (σ → Fin p) → MvPowerSeries σ N) :
    MvPowerSeries σ N :=
  ∑ I, ∑ J, C (unitMonomial u I) * (MvPowerSeries.monomial (maximalIdeal J) (1 : N) * f I J ^ p)

lemma coeff_series (u : τ → N) (f : (τ → Fin p) → (σ → Fin p) → MvPowerSeries σ N) (J' : σ → Fin p)
    (K' : σ →₀ ℕ) : coeff (maximalIdeal J' + p • K') (seriesSupport u f) = ∑ I, unitMonomial u I * coeff K' (f I J') ^ p := by
  simp only [seriesSupport, map_sum, coeff_C_mul, coeff_monomial_mul_pow]
  simp [mul_ite, Finset.sum_ite_eq']

lemma le_rpow_of_pow_le {a B : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (h : a ^ p ≤ B) :
    a ≤ B ^ ((p : ℝ)⁻¹) := by
  have hp0 : p ≠ 0 := hp.out.ne_zero
  rw [← pow_le_pow_iff_left₀ ha (Real.rpow_nonneg hB _) hp0, Real.rpow_inv_natCast_pow hB hp0]
  exact h

lemma norm_pow_le_series {u : τ → N} (hu : IsOrthogonalBasis p u)
    (f : (τ → Fin p) → (σ → Fin p) → MvPowerSeries σ N) (hS : IsBounded (seriesSupport u f))
    (I₀ : τ → Fin p) (J₀ : σ → Fin p) :
    IsBounded (f I₀ J₀) ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f I₀ J₀) ^ p ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (seriesSupport u f) := by
  have hc : ∀ K', ‖coeff K' (f I₀ J₀)‖ ^ p ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (seriesSupport u f) := by
    intro K'
    have h1 := (hu.2 (fun I => coeff K' (f I J₀)) I₀).1
    have h3 : ‖∑ I, unitMonomial u I * coeff K' (f I J₀) ^ p‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (seriesSupport u f) := by
      rw [← coeff_series]; exact norm_coeff_le_supNorm hS _
    exact h1.trans h3
  have hB := supNorm_nonneg (seriesSupport u f)
  have hle : ∀ K', ‖coeff K' (f I₀ J₀)‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (seriesSupport u f) ^ ((p : ℝ)⁻¹) := fun K' =>
    le_rpow_of_pow_le (norm_nonneg _) hB (hc K')
  refine ⟨⟨_, hle⟩, ?_⟩
  have h2 : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f I₀ J₀) ≤ _ := supNorm_le (Real.rpow_nonneg hB _) hle
  calc Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f I₀ J₀) ^ p ≤ (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (seriesSupport u f) ^ ((p : ℝ)⁻¹)) ^ p :=
        pow_le_pow_left₀ (supNorm_nonneg _) h2 p
    _ = _ := Real.rpow_inv_natCast_pow hB hp.out.ne_zero

lemma exists_seriesSupport_of_isOrthogonalBasis {u : τ → N} (hu : IsOrthogonalBasis p u) (F : MvPowerSeries σ N) (hF : IsBounded F) :
    ∃ f : (τ → Fin p) → (σ → Fin p) → MvPowerSeries σ N, (∀ I J, IsBounded (f I J)) ∧ F = seriesSupport u f := by
  choose a ha using hu.1
  let f : (τ → Fin p) → (σ → Fin p) → MvPowerSeries σ N :=
    fun I J K' => a (coeff (maximalIdeal J + p • K') F) I
  have hS : F = seriesSupport u f := by
    ext K
    rw [← digits_div (p := p) K, coeff_series]
    exact ha _
  refine ⟨f, fun I J => ?_, hS⟩
  exact (norm_pow_le_series hu f (hS ▸ hF) I J).1

lemma hasBoundedCoeffs_monomial (n : σ →₀ ℕ) : IsBounded (MvPowerSeries.monomial n (1 : N)) := by
  refine hasBoundedCoeffs_of_le (C := 1) fun K => ?_
  rw [coeff_monomial]; split_ifs <;> simp

lemma isBounded_seriesSupport (u : τ → N) (f : (τ → Fin p) → (σ → Fin p) → MvPowerSeries σ N)
    (hf : ∀ I J, IsBounded (f I J)) : IsBounded (seriesSupport u f) := by
  refine hasBoundedCoeffs_sum _ _ fun I _ => hasBoundedCoeffs_sum _ _ fun J _ => ?_
  exact hasBoundedCoeffs_mul (hasBoundedCoeffs_C _) (hasBoundedCoeffs_mul (hasBoundedCoeffs_monomial _) (hasBoundedCoeffs_pow (hf I J) p))

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.SeriesFields
