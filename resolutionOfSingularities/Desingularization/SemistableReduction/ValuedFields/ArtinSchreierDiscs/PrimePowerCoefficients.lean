import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.SubstitutionInverse
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ThickeningInverse

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {P : Type u} [NormedField P] {p : ℕ} [Fact p.Prime]
  [CharP P p]

lemma coeff_pow_prime_eq_smul (h : MvPowerSeries σ P) (I : σ →₀ ℕ) : coeff (p • I) (h ^ p) = coeff I h ^ p := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  rw [← map_frobenius_expand p hp, coeff_map, coeff_expand_smul, frobenius_def]

lemma coeff_pow_prime_of_not_dvd (h : MvPowerSeries σ P) {J : σ →₀ ℕ} {m : σ} (hm : ¬ p ∣ J m) :
    coeff J (h ^ p) = 0 := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  rw [← map_frobenius_expand p hp, coeff_map, coeff_expand_of_not_dvd p hp h hm, map_zero]

lemma exists_smul_of_dvd {J : σ →₀ ℕ} (h : ∀ m, p ∣ J m) : ∃ I : σ →₀ ℕ, J = p • I :=
  ⟨J.mapRange (· / p) (Nat.zero_div p), by ext m; simp [Nat.mul_div_cancel' (h m)]⟩

variable (p) in
noncomputable def constantCoeff (rt : P → P) (f : MvPowerSeries σ P) : MvPowerSeries σ P :=
  fun I => rt (coeff (p • I) f)

variable {rt : P → P} (hrt : ∀ x, rt x ^ p = x) (f : MvPowerSeries σ P)
include hrt

lemma coeff_constantCoeff_pow_prime_of_dvd {J : σ →₀ ℕ} (h : ∀ m, p ∣ J m) : coeff J (constantCoeff p rt f ^ p) = coeff J f := by
  obtain ⟨I, rfl⟩ := exists_smul_of_dvd h
  rw [coeff_pow_prime_eq_smul]; exact hrt _

variable (p) in
noncomputable def weightedSeries (rt : P → P) (f : MvPowerSeries σ P) (κ : P) : MvPowerSeries σ P :=
  C κ⁻¹ * (f - constantCoeff p rt f ^ p)

omit hrt in
lemma eq_explicit {κ : P} (hκ : κ ≠ 0) : f = C κ * weightedSeries p rt f κ + constantCoeff p rt f ^ p := by
  unfold weightedSeries
  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hκ, map_one, one_mul, sub_add_cancel]

lemma coeff_series_of_dvd (κ : P) {J : σ →₀ ℕ} (h : ∀ m, p ∣ J m) : coeff J (weightedSeries p rt f κ) = 0 := by
  rw [weightedSeries, coeff_C_mul, map_sub, coeff_constantCoeff_pow_prime_of_dvd hrt f h, sub_self, mul_zero]

omit hrt in
lemma coeff_series_of_not_dvd (κ : P) {J : σ →₀ ℕ} {m : σ} (hm : ¬ p ∣ J m) :
    coeff J (weightedSeries p rt f κ) = κ⁻¹ * coeff J f := by
  rw [weightedSeries, coeff_C_mul, map_sub, coeff_pow_prime_of_not_dvd _ hm, sub_zero]

end

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {P : Type u} [NormedField P] [IsUltrametricDist P]
  {p : ℕ} [Fact p.Prime] [CharP P p]

lemma eq_monomial_of_degree {d : σ →₀ ℕ} {i : σ} (h1 : 1 ≤ d i) (h2 : d.degree < 2) :
    d = Finsupp.single i 1 := by
  have hdeg : d.degree = d i + ∑ s ∈ Finset.univ.erase i, d s := by
    rw [Finsupp.degree_eq_sum, Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hz : ∑ s ∈ Finset.univ.erase i, d s = 0 := by omega
  rw [Finset.sum_eq_zero_iff] at hz
  ext m
  by_cases hm : m = i
  · subst hm; simp; omega
  · rw [Finsupp.single_apply, if_neg (Ne.symm hm)]
    exact hz m (Finset.mem_erase.2 ⟨hm, Finset.mem_univ _⟩)

variable {rt : P → P} (hrt : ∀ x, rt x ^ p = x) (f : MvPowerSeries σ P) (i : σ)
include hrt

lemma unit_constantCoeff : MvPowerSeries.constantCoeff (weightedSeries p rt f (coeff (Finsupp.single i 1) f) - X i) = 0 := by
  rw [map_sub, constantCoeff_X, sub_zero, ← coeff_zero_eq_constantCoeff_apply,
    coeff_series_of_dvd hrt f _ (fun m => by simp)]

omit hrt in
lemma unit_spec (hκ : coeff (Finsupp.single i 1) f ≠ 0) :
    ∀ d : σ →₀ ℕ, coeff d (weightedSeries p rt f (coeff (Finsupp.single i 1) f) - X i) ≠ 0 → 1 ≤ d i →
      2 ≤ d.degree := by
  intro d hd h1
  by_contra h2
  push Not at h2
  obtain rfl := eq_monomial_of_degree h1 h2
  apply hd
  have hnd : ¬ p ∣ (Finsupp.single i 1 : σ →₀ ℕ) i := by
    simpa using (Fact.out : p.Prime).not_dvd_one
  rw [map_sub, coeff_series_of_not_dvd f _ hnd, coeff_X, if_pos rfl, inv_mul_cancel₀ hκ, sub_self]

lemma isIntegral_series (hκ : coeff (Finsupp.single i 1) f ≠ 0)
    (hpd : ∀ m I, ‖coeff I (AdditiveCurves.pairing m f)‖ ≤ ‖coeff (Finsupp.single i 1) f‖)
    (hnat : ∀ n : ℕ, ¬ p ∣ n → ‖(n : P)‖ = 1) :
    ∀ J, ‖coeff J (weightedSeries p rt f (coeff (Finsupp.single i 1) f))‖ ≤ 1 := by
  intro J
  by_cases h : ∀ m, p ∣ J m
  · rw [coeff_series_of_dvd hrt f _ h]; simp
  · push Not at h
    obtain ⟨m, hm⟩ := h
    rw [coeff_series_of_not_dvd f _ hm, norm_mul, norm_inv]
    have hJm : 1 ≤ J m := Nat.pos_of_ne_zero (fun h0 => hm (h0 ▸ dvd_zero p))
    have hle : Finsupp.single m 1 ≤ J := Finsupp.single_le_iff.2 hJm
    obtain ⟨J', hJ⟩ : ∃ J' : σ →₀ ℕ, J' + Finsupp.single m 1 = J := ⟨_, tsub_add_cancel_of_le hle⟩
    have hJ'm : J' m + 1 = J m := by
      have := congrArg (fun K : σ →₀ ℕ => K m) hJ
      simpa using this
    have := hpd m J'
    change ‖((J' m + 1 : ℕ) : P) * coeff (J' + Finsupp.single m 1) f‖ ≤ _ at this
    rw [hJ, hJ'm, norm_mul, hnat _ hm, one_mul] at this
    rw [inv_mul_le_iff₀ (norm_pos_iff.2 hκ), mul_one]
    exact this

lemma isIntegral_unit (hκ : coeff (Finsupp.single i 1) f ≠ 0)
    (hpd : ∀ m I, ‖coeff I (AdditiveCurves.pairing m f)‖ ≤ ‖coeff (Finsupp.single i 1) f‖)
    (hnat : ∀ n : ℕ, ¬ p ∣ n → ‖(n : P)‖ = 1) :
    ∀ J, ‖coeff J (weightedSeries p rt f (coeff (Finsupp.single i 1) f) - X i)‖ ≤ 1 := fun J => by
  rw [map_sub]
  exact (norm_sub_le_max_norm _ _).trans (max_le (isIntegral_series hrt f i hκ hpd hnat J) (isIntegral_X i J))

omit [Fintype σ] [DecidableEq σ] [IsUltrametricDist P] in
lemma constantCoeff_norm_le {B : ℝ} (hB : ∀ I, ‖coeff I f‖ ≤ B) : ∀ I, ‖coeff I (constantCoeff p rt f)‖ ≤ max 1 B := by
  intro I
  change ‖rt (coeff (p • I) f)‖ ≤ _
  by_cases h : ‖rt (coeff (p • I) f)‖ ≤ 1
  · exact h.trans (le_max_left _ _)
  · push Not at h
    have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    calc ‖rt (coeff (p • I) f)‖ ≤ ‖rt (coeff (p • I) f)‖ ^ p := le_self_pow₀ h.le hp
      _ = ‖coeff (p • I) f‖ := by rw [← norm_pow, hrt]
      _ ≤ B := hB _
      _ ≤ max 1 B := le_max_right _ _

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ThickeningInverse
