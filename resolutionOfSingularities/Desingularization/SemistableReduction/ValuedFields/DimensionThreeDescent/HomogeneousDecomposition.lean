import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.WeightFunction
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.MultiplicativeWeightNorm

section
variable {n p : ℕ} [hp : Fact p.Prime]

noncomputable def exponent (K : Fin n → Fin p) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun s => (K s : ℕ)

lemma extension_apply (K : Fin n → Fin p) (s : Fin n) : exponent K s = K s := by simp [exponent]

def residueField (M : Fin n →₀ ℕ) : Fin n → Fin p := fun s => ⟨M s % p, Nat.mod_lt _ hp.out.pos⟩

noncomputable def quotientMap (p : ℕ) (M : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.mapRange (fun k => k / p) (Nat.zero_div p) M

lemma extension_add (M : Fin n →₀ ℕ) : exponent (residueField (p := p) M) + p • quotientMap p M = M := by
  ext s; simp [exponent, residueField, quotientMap, Nat.mod_add_div]

lemma not_dvd_coeff {k j l : ℕ} (hk : k < p) (hj : j < p) (hne : k ≠ j) (hjl : j ≤ k + p * l) :
    ¬ p ∣ (k + p * l - j) := by
  rintro ⟨q, hq⟩
  have h1 : k + p * l = j + p * q := by omega
  have h2 := congrArg (· % p) h1
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hj] at h2
  exact hne h2

variable {R : Type u} [CommRing R] [CharP R p]

lemma coeff_pow_char (g : MvPowerSeries (Fin n) R) (M : Fin n →₀ ℕ) :
    coeff M (g ^ p) = (coeff M (expand p hp.out.ne_zero g)) ^ p := by
  haveI : ExpChar R p := ExpChar.prime hp.out
  rw [← map_frobenius_expand p hp.out.ne_zero, coeff_map, frobenius_def]

theorem coeff_decomposition (g : (Fin n → Fin p) → MvPowerSeries (Fin n) R) (K : Fin n → Fin p)
    (L : Fin n →₀ ℕ) :
    coeff (exponent K + p • L) (∑ J, monomial (exponent J) (1 : R) * g J ^ p) = (coeff L (g K)) ^ p := by
  rw [map_sum, Finset.sum_eq_single K]
  · rw [coeff_monomial_mul, if_pos le_self_add, one_mul, add_tsub_cancel_left, coeff_pow_char,
      coeff_expand_smul]
  · intro J _ hJK
    rw [coeff_monomial_mul]
    split_ifs with hle
    · obtain ⟨s, hs⟩ : ∃ s, J s ≠ K s := by
        by_contra h; push Not at h; exact hJK (funext h)
      have hle' := Finsupp.le_def.1 hle s
      simp only [extension_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hle'
      rw [coeff_pow_char, coeff_expand_of_not_dvd p hp.out.ne_zero _ (i := s), zero_pow hp.out.ne_zero,
        mul_zero]
      simp only [Finsupp.tsub_apply, extension_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      exact not_dvd_coeff (K s).2 (J s).2 (fun h => hs (Fin.ext h).symm) hle'
    · rfl
  · intro h; exact absurd (Finset.mem_univ K) h

end

section
variable {n p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CharP Ω p]

noncomputable def degree (rt : Ω → Ω) (f : MvPowerSeries (Fin n) Ω) (K : Fin n → Fin p) :
    MvPowerSeries (Fin n) Ω := fun L => rt (coeff (exponent K + p • L) f)

lemma coeff_homogeneousComponent (rt : Ω → Ω) (f : MvPowerSeries (Fin n) Ω) (K : Fin n → Fin p) (L : Fin n →₀ ℕ) :
    coeff L (degree rt f K) = rt (coeff (exponent K + p • L) f) := rfl

theorem decomposition_eq (rt : Ω → Ω) (hrt : ∀ c, rt c ^ p = c) (f : MvPowerSeries (Fin n) Ω) :
    f = ∑ J : Fin n → Fin p, monomial (exponent J) (1 : Ω) * degree rt f J ^ p := by
  ext M
  rw [← extension_add (p := p) M, coeff_decomposition, coeff_homogeneousComponent, hrt]

lemma isBounded_homogeneousComponent (rt : Ω → Ω) (hrt : ∀ c, rt c ^ p = c) {f : MvPowerSeries (Fin n) Ω} (hf : IsBounded f)
    (K : Fin n → Fin p) : IsBounded (degree rt f K) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨max 1 C, fun L => ?_⟩
  rw [coeff_homogeneousComponent]
  set c := coeff (exponent K + p • L) f
  have h1 : ‖rt c‖ ^ p = ‖c‖ := by rw [← norm_pow, hrt]
  by_cases h : ‖rt c‖ ≤ 1
  · exact le_max_of_le_left h
  · exact le_max_of_le_right ((le_self_pow₀ (not_le.1 h).le hp.out.ne_zero).trans (h1 ▸ hC _))

lemma isBounded_monomial (e : Fin n →₀ ℕ) : IsBounded (monomial e (1 : Ω)) :=
  ⟨1, fun I => by rw [coeff_monomial]; split_ifs <;> simp⟩

lemma isBounded_sum_decomposition (g : (Fin n → Fin p) → MvPowerSeries (Fin n) Ω) (hg : ∀ J, IsBounded (g J)) :
    IsBounded (∑ J, monomial (exponent J) (1 : Ω) * g J ^ p) :=
  hasBoundedCoeffs_sum _ _ fun J _ => hasBoundedCoeffs_mul (isBounded_monomial _) (hasBoundedCoeffs_pow (hg J) _)

theorem le_weight_decomposition {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (g : (Fin n → Fin p) → MvPowerSeries (Fin n) Ω)
    (hg : ∀ J, IsBounded (g J)) (K : Fin n → Fin p) :
    r ^ (exponent K).degree * WeightSpace r (g K) ^ p ≤ WeightSpace r (∑ J, monomial (exponent J) (1 : Ω) * g J ^ p) := by
  have hy := isBounded_sum_decomposition g hg
  have hK : 0 < r ^ (exponent K).degree := pow_pos hr0 _
  rw [← weight_pow (hg K) hr0 hr1, mul_comm, ← le_div_iff₀ hK]
  refine weight_le fun M => ?_
  by_cases hM : ∀ s, p ∣ M s
  · obtain ⟨L, hL⟩ : ∃ L, M = p • L := ⟨quotientMap p M, by
      ext s; simp [quotientMap]; exact (Nat.mul_div_cancel' (hM s)).symm⟩
    subst hL
    rw [coeff_pow_char, coeff_expand_smul, le_div_iff₀ hK]
    have h2 := le_weight hy hr0.le hr1 (exponent K + p • L)
    rw [coeff_decomposition] at h2
    calc ‖coeff L (g K) ^ p‖ * r ^ (p • L).degree * r ^ (exponent K).degree
        = ‖coeff L (g K) ^ p‖ * r ^ (exponent K + p • L).degree := by
          rw [map_add, pow_add]; ring
      _ ≤ _ := h2
  · push Not at hM
    obtain ⟨s, hs⟩ := hM
    rw [coeff_pow_char, coeff_expand_of_not_dvd p hp.out.ne_zero _ hs, zero_pow hp.out.ne_zero,
      norm_zero, zero_mul]
    exact div_nonneg (weight_nonneg hr0.le _) hK.le

end
end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.MultiplicativeWeightNorm
