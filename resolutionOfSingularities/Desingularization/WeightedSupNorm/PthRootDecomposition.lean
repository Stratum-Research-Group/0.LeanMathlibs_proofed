import Desingularization.WeightedSupNorm.WeightedSupNorm

open MvPowerSeries Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm

section
variable {n p : ℕ} [hp : Fact p.Prime]

noncomputable def reducedExponent (K : Fin n → Fin p) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun s => (K s : ℕ)

lemma reducedExponent_apply (K : Fin n → Fin p) (s : Fin n) : reducedExponent K s = K s := by simp [reducedExponent]

def exponentMod (M : Fin n →₀ ℕ) : Fin n → Fin p := fun s => ⟨M s % p, Nat.mod_lt _ hp.out.pos⟩

noncomputable def exponentDiv (p : ℕ) (M : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.mapRange (fun k => k / p) (Nat.zero_div p) M

lemma reducedExponent_exponentMod_add_smul_exponentDiv (M : Fin n →₀ ℕ) : reducedExponent (exponentMod (p := p) M) + p • exponentDiv p M = M := by
  ext s; simp [reducedExponent, exponentMod, exponentDiv, Nat.mod_add_div]

lemma not_dvd_add_mul_sub {k j l : ℕ} (hk : k < p) (hj : j < p) (hne : k ≠ j) (hjl : j ≤ k + p * l) :
    ¬ p ∣ (k + p * l - j) := by
  rintro ⟨q, hq⟩
  have h1 : k + p * l = j + p * q := by omega
  have h2 := congrArg (· % p) h1
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hj] at h2
  exact hne h2

variable {R : Type u} [CommRing R] [CharP R p]

lemma coeff_pow_eq_coeff_expand_pow (g : MvPowerSeries (Fin n) R) (M : Fin n →₀ ℕ) :
    coeff M (g ^ p) = (coeff M (expand p hp.out.ne_zero g)) ^ p := by
  haveI : ExpChar R p := ExpChar.prime hp.out
  rw [← map_frobenius_expand p hp.out.ne_zero, coeff_map, frobenius_def]

theorem coeff_sum_monomial_mul_pow (g : (Fin n → Fin p) → MvPowerSeries (Fin n) R) (K : Fin n → Fin p)
    (L : Fin n →₀ ℕ) :
    coeff (reducedExponent K + p • L) (∑ J, monomial (reducedExponent J) (1 : R) * g J ^ p) = (coeff L (g K)) ^ p := by
  rw [map_sum, Finset.sum_eq_single K]
  · rw [coeff_monomial_mul, if_pos le_self_add, one_mul, add_tsub_cancel_left, coeff_pow_eq_coeff_expand_pow,
      coeff_expand_smul]
  · intro J _ hJK
    rw [coeff_monomial_mul]
    split_ifs with hle
    · obtain ⟨s, hs⟩ : ∃ s, J s ≠ K s := by
        by_contra h; push Not at h; exact hJK (funext h)
      have hle' := Finsupp.le_def.1 hle s
      simp only [reducedExponent_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hle'
      rw [coeff_pow_eq_coeff_expand_pow, coeff_expand_of_not_dvd p hp.out.ne_zero _ (i := s), zero_pow hp.out.ne_zero,
        mul_zero]
      simp only [Finsupp.tsub_apply, reducedExponent_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      exact not_dvd_add_mul_sub (K s).2 (J s).2 (fun h => hs (Fin.ext h).symm) hle'
    · rfl
  · intro h; exact absurd (Finset.mem_univ K) h

end

section
variable {n p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CharP Ω p]

noncomputable def pthRootPart (rt : Ω → Ω) (f : MvPowerSeries (Fin n) Ω) (K : Fin n → Fin p) :
    MvPowerSeries (Fin n) Ω := fun L => rt (coeff (reducedExponent K + p • L) f)

lemma coeff_pthRootPart (rt : Ω → Ω) (f : MvPowerSeries (Fin n) Ω) (K : Fin n → Fin p) (L : Fin n →₀ ℕ) :
    coeff L (pthRootPart rt f K) = rt (coeff (reducedExponent K + p • L) f) := rfl

theorem eq_sum_monomial_mul_pthRootPart_pow (rt : Ω → Ω) (hrt : ∀ c, rt c ^ p = c) (f : MvPowerSeries (Fin n) Ω) :
    f = ∑ J : Fin n → Fin p, monomial (reducedExponent J) (1 : Ω) * pthRootPart rt f J ^ p := by
  ext M
  rw [← reducedExponent_exponentMod_add_smul_exponentDiv (p := p) M, coeff_sum_monomial_mul_pow, coeff_pthRootPart, hrt]

lemma hasBoundedCoeffs_pthRootPart (rt : Ω → Ω) (hrt : ∀ c, rt c ^ p = c) {f : MvPowerSeries (Fin n) Ω} (hf : HasBoundedCoeffs f)
    (K : Fin n → Fin p) : HasBoundedCoeffs (pthRootPart rt f K) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨max 1 C, fun L => ?_⟩
  rw [coeff_pthRootPart]
  set c := coeff (reducedExponent K + p • L) f
  have h1 : ‖rt c‖ ^ p = ‖c‖ := by rw [← norm_pow, hrt]
  by_cases h : ‖rt c‖ ≤ 1
  · exact le_max_of_le_left h
  · exact le_max_of_le_right ((le_self_pow₀ (not_le.1 h).le hp.out.ne_zero).trans (h1 ▸ hC _))

lemma hasBoundedCoeffs_monomial (e : Fin n →₀ ℕ) : HasBoundedCoeffs (monomial e (1 : Ω)) :=
  ⟨1, fun I => by rw [coeff_monomial]; split_ifs <;> simp⟩

lemma hasBoundedCoeffs_sum_monomial_mul_pow (g : (Fin n → Fin p) → MvPowerSeries (Fin n) Ω) (hg : ∀ J, HasBoundedCoeffs (g J)) :
    HasBoundedCoeffs (∑ J, monomial (reducedExponent J) (1 : Ω) * g J ^ p) :=
  hasBoundedCoeffs_sum _ _ fun J _ => hasBoundedCoeffs_mul (hasBoundedCoeffs_monomial _) (hasBoundedCoeffs_pow (hg J) _)

theorem pow_mul_weightedSupNorm_pow_le {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (g : (Fin n → Fin p) → MvPowerSeries (Fin n) Ω)
    (hg : ∀ J, HasBoundedCoeffs (g J)) (K : Fin n → Fin p) :
    r ^ (reducedExponent K).degree * weightedSupNorm r (g K) ^ p ≤ weightedSupNorm r (∑ J, monomial (reducedExponent J) (1 : Ω) * g J ^ p) := by
  have hy := hasBoundedCoeffs_sum_monomial_mul_pow g hg
  have hK : 0 < r ^ (reducedExponent K).degree := pow_pos hr0 _
  rw [← weightedSupNorm_pow (hg K) hr0 hr1, mul_comm, ← le_div_iff₀ hK]
  refine weightedSupNorm_le fun M => ?_
  by_cases hM : ∀ s, p ∣ M s
  · obtain ⟨L, hL⟩ : ∃ L, M = p • L := ⟨exponentDiv p M, by
      ext s; simp [exponentDiv]; exact (Nat.mul_div_cancel' (hM s)).symm⟩
    subst hL
    rw [coeff_pow_eq_coeff_expand_pow, coeff_expand_smul, le_div_iff₀ hK]
    have h2 := le_weightedSupNorm hy hr0.le hr1 (reducedExponent K + p • L)
    rw [coeff_sum_monomial_mul_pow] at h2
    calc ‖coeff L (g K) ^ p‖ * r ^ (p • L).degree * r ^ (reducedExponent K).degree
        = ‖coeff L (g K) ^ p‖ * r ^ (reducedExponent K + p • L).degree := by
          rw [map_add, pow_add]; ring
      _ ≤ _ := h2
  · push Not at hM
    obtain ⟨s, hs⟩ := hM
    rw [coeff_pow_eq_coeff_expand_pow, coeff_expand_of_not_dvd p hp.out.ne_zero _ hs, zero_pow hp.out.ne_zero,
      norm_zero, zero_mul]
    exact div_nonneg (weightedSupNorm_nonneg hr0.le _) hK.le

end
end Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm
