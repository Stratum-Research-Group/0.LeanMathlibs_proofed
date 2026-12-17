import Desingularization.LogResolution.ContractionFlows.SubstInverseLimit
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.SubstitutionInverseLimit

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {P : Type u} [NormedField P] {p : ℕ} [Fact p.Prime]
  [CharP P p]

lemma coeff_nsmul_pow_eq_coeff_pow (h : MvPowerSeries σ P) (I : σ →₀ ℕ) : coeff (p • I) (h ^ p) = coeff I h ^ p := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  rw [← map_frobenius_expand p hp, coeff_map, coeff_expand_smul, frobenius_def]

lemma coeff_pow_eq_zero_of_not_dvd (h : MvPowerSeries σ P) {J : σ →₀ ℕ} {m : σ} (hm : ¬ p ∣ J m) :
    coeff J (h ^ p) = 0 := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  rw [← map_frobenius_expand p hp, coeff_map, coeff_expand_of_not_dvd p hp h hm, map_zero]

lemma exists_eq_nsmul_of_dvd {J : σ →₀ ℕ} (h : ∀ m, p ∣ J m) : ∃ I : σ →₀ ℕ, J = p • I :=
  ⟨J.mapRange (· / p) (Nat.zero_div p), by ext m; simp [Nat.mul_div_cancel' (h m)]⟩

variable (p) in
noncomputable def pthRootCoeffSeries (rt : P → P) (f : MvPowerSeries σ P) : MvPowerSeries σ P :=
  fun I => rt (coeff (p • I) f)

variable {rt : P → P} (hrt : ∀ x, rt x ^ p = x) (f : MvPowerSeries σ P)
include hrt

lemma coeff_pthRootCoeffSeries_pow_of_dvd {J : σ →₀ ℕ} (h : ∀ m, p ∣ J m) : coeff J (pthRootCoeffSeries p rt f ^ p) = coeff J f := by
  obtain ⟨I, rfl⟩ := exists_eq_nsmul_of_dvd h
  rw [coeff_nsmul_pow_eq_coeff_pow]
  exact hrt _

variable (p) in
noncomputable def remainderDivSeries (rt : P → P) (f : MvPowerSeries σ P) (κ : P) : MvPowerSeries σ P :=
  C κ⁻¹ * (f - pthRootCoeffSeries p rt f ^ p)

omit hrt in
lemma eq_C_mul_remainderDivSeries_add_pow {κ : P} (hκ : κ ≠ 0) : f = C κ * remainderDivSeries p rt f κ + pthRootCoeffSeries p rt f ^ p := by
  unfold remainderDivSeries
  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hκ, map_one, one_mul, sub_add_cancel]

lemma coeff_remainderDivSeries_of_dvd (κ : P) {J : σ →₀ ℕ} (h : ∀ m, p ∣ J m) : coeff J (remainderDivSeries p rt f κ) = 0 := by
  rw [remainderDivSeries, coeff_C_mul, map_sub, coeff_pthRootCoeffSeries_pow_of_dvd hrt f h, sub_self, mul_zero]

omit hrt in
lemma coeff_remainderDivSeries_of_not_dvd (κ : P) {J : σ →₀ ℕ} {m : σ} (hm : ¬ p ∣ J m) :
    coeff J (remainderDivSeries p rt f κ) = κ⁻¹ * coeff J f := by
  rw [remainderDivSeries, coeff_C_mul, map_sub, coeff_pow_eq_zero_of_not_dvd _ hm, sub_zero]

end

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {P : Type u} [NormedField P] [IsUltrametricDist P]
  {p : ℕ} [Fact p.Prime] [CharP P p]

lemma eq_single_of_degree_lt_two {d : σ →₀ ℕ} {i : σ} (h1 : 1 ≤ d i) (h2 : d.degree < 2) :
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

lemma constantCoeff_remainderDivSeries_sub_X : constantCoeff (remainderDivSeries p rt f (coeff (Finsupp.single i 1) f) - X i) = 0 := by
  rw [map_sub, constantCoeff_X, sub_zero, ← coeff_zero_eq_constantCoeff_apply,
    coeff_remainderDivSeries_of_dvd hrt f _ (fun m => by simp)]

omit hrt in
lemma two_le_degree_of_coeff_remainderDivSeries_sub_X_ne_zero (hκ : coeff (Finsupp.single i 1) f ≠ 0) :
    ∀ d : σ →₀ ℕ, coeff d (remainderDivSeries p rt f (coeff (Finsupp.single i 1) f) - X i) ≠ 0 → 1 ≤ d i →
      2 ≤ d.degree := by
  intro d hd h1
  by_contra h2
  push Not at h2
  obtain rfl := eq_single_of_degree_lt_two h1 h2
  apply hd
  have hnd : ¬ p ∣ (Finsupp.single i 1 : σ →₀ ℕ) i := by
    simpa using (Fact.out : p.Prime).not_dvd_one
  rw [map_sub, coeff_remainderDivSeries_of_not_dvd f _ hnd, coeff_X, if_pos rfl, inv_mul_cancel₀ hκ, sub_self]

lemma norm_coeff_remainderDivSeries_le_one (hκ : coeff (Finsupp.single i 1) f ≠ 0)
    (hpd : ∀ m I, ‖coeff I (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m f)‖ ≤ ‖coeff (Finsupp.single i 1) f‖)
    (hnat : ∀ n : ℕ, ¬ p ∣ n → ‖(n : P)‖ = 1) :
    ∀ J, ‖coeff J (remainderDivSeries p rt f (coeff (Finsupp.single i 1) f))‖ ≤ 1 := by
  intro J
  by_cases h : ∀ m, p ∣ J m
  · rw [coeff_remainderDivSeries_of_dvd hrt f _ h]; simp
  · push Not at h
    obtain ⟨m, hm⟩ := h
    rw [coeff_remainderDivSeries_of_not_dvd f _ hm, norm_mul, norm_inv]
    have hJm : 1 ≤ J m := Nat.pos_of_ne_zero (fun h0 => hm (h0 ▸ dvd_zero p))
    have hle : Finsupp.single m 1 ≤ J := Finsupp.single_le_iff.2 hJm
    obtain ⟨J', hJ⟩ : ∃ J' : σ →₀ ℕ, J' + Finsupp.single m 1 = J :=
      ⟨_, tsub_add_cancel_of_le hle⟩
    have hJ'm : J' m + 1 = J m := by
      have := congrArg (fun K : σ →₀ ℕ => K m) hJ
      simpa using this
    have := hpd m J'
    change ‖((J' m + 1 : ℕ) : P) * coeff (J' + Finsupp.single m 1) f‖ ≤ _ at this
    rw [hJ, hJ'm, norm_mul, hnat _ hm, one_mul] at this
    rw [inv_mul_le_iff₀ (norm_pos_iff.2 hκ), mul_one]
    exact this

lemma norm_coeff_remainderDivSeries_sub_X_le_one (hκ : coeff (Finsupp.single i 1) f ≠ 0)
    (hpd : ∀ m I, ‖coeff I (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m f)‖ ≤ ‖coeff (Finsupp.single i 1) f‖)
    (hnat : ∀ n : ℕ, ¬ p ∣ n → ‖(n : P)‖ = 1) :
    ∀ J, ‖coeff J (remainderDivSeries p rt f (coeff (Finsupp.single i 1) f) - X i)‖ ≤ 1 := fun J => by
  rw [map_sub]
  exact (norm_sub_le_max _ _).trans (max_le (norm_coeff_remainderDivSeries_le_one hrt f i hκ hpd hnat J) (norm_coeff_X_le_one i J))

omit [Fintype σ] [DecidableEq σ] [IsUltrametricDist P] in
lemma norm_coeff_pthRootCoeffSeries_le {B : ℝ} (hB : ∀ I, ‖coeff I f‖ ≤ B) : ∀ I, ‖coeff I (pthRootCoeffSeries p rt f)‖ ≤ max 1 B := by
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

end Desingularization.LogResolution.ArtinSchreierFlows.SubstitutionInverseLimit
