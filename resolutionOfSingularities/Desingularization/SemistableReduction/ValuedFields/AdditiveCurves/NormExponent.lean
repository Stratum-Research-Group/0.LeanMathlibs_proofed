import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.BoundedCoefficients
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.PowerSeriesBounds

variable {K : Type u} [Field K] {n : ℕ} {p : ℕ} [hp : Fact p.Prime] [CharP K p]

lemma coeff_mul_pow_char (N : ℕ) (P Q : MvPowerSeries (Fin n) K) (m : Fin n →₀ ℕ)
    (hm : ∀ i, m i < p ^ N) :
    MvPowerSeries.coeff m (P * Q ^ p ^ N) =
      MvPowerSeries.coeff m P * (MvPowerSeries.constantCoeff Q) ^ p ^ N := by
  classical
  have : ExpChar K p := ExpChar.prime hp.out
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hQ : Q ^ p ^ N = MvPowerSeries.map (iterateFrobenius K p N)
      (MvPowerSeries.expand (p ^ N) (pow_ne_zero N hp0) Q) :=
    (MvPowerSeries.map_iterateFrobenius_expand p hp0 Q N).symm
  rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single (m, 0)]
  · rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow]
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have hb : b ≠ 0 := by
      rintro rfl; apply hne; simp at hab; simp [hab]
    obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
      by_contra h; push Not at h; exact hb (Finsupp.ext h)
    have hbi : b i < p ^ N := lt_of_le_of_lt (by rw [← hab]; simp) (hm i)
    have hnd : ¬ p ^ N ∣ b i := fun hd => hi (Nat.eq_zero_of_dvd_of_lt hd hbi)
    rw [hQ, MvPowerSeries.coeff_map, MvPowerSeries.coeff_expand_of_not_dvd _ _ _ hnd, map_zero,
      mul_zero]
  · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero m)) h

def normExponent (p N : ℕ) : ℕ := ∑ m ∈ Finset.range N, p ^ m

lemma exponent_succ_le (M : ℕ) : normExponent p M + 1 ≤ p ^ M := by
  have h2 := hp.out.two_le
  induction M with
  | zero => simp [normExponent]
  | succ M ih =>
    simp only [normExponent, Finset.sum_range_succ] at ih ⊢
    rw [pow_succ]
    nlinarith [Nat.one_le_pow M p hp.out.pos]

lemma exists_bound_nat (I : Fin n →₀ ℕ) : ∃ N, (∀ i, I i < p ^ N) ∧ normExponent p N ≤ 2 * I.degree := by
  have h1 := hp.out.one_lt
  by_cases hd : I.degree = 0
  · refine ⟨0, fun i => ?_, by simp [normExponent]⟩
    have := Finsupp.le_degree i I
    simp; omega
  · refine ⟨Nat.log p I.degree + 1, fun i => ?_, ?_⟩
    · exact lt_of_le_of_lt (Finsupp.le_degree i I) (Nat.lt_pow_succ_log_self h1 _)
    · have a := exponent_succ_le (p := p) (Nat.log p I.degree)
      have b := Nat.pow_log_le_self p hd
      simp only [normExponent, Finset.sum_range_succ] at a ⊢
      omega

variable (v : Valuation K ℝ≥0) (τ : Fin n → K)

lemma term_eq (N : ℕ) (J : Fin n → ℕ) (I : Fin n → Fin p) (a : K) :
    monomial τ (J + p ^ N • fun i => (I i : ℕ)) * a ^ p ^ (N + 1) =
      monomial τ J * (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial τ I * a ^ p) ^ p ^ N := by
  rw [monotone_add, monotone_smul, mul_pow, ← pow_mul, pow_succ', mul_comm p (p ^ N)]
  simp only [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial, monomial]
  ring

lemma exists_decomposition {c : ℝ≥0} (hO : IsAdaptedBasis v p τ c) (N : ℕ) (g : K) :
    ∃ (ι : Type) (_ : Fintype ι) (J : ι → Fin n → ℕ) (b : ι → K),
      g = ∑ t, monomial τ (J t) * b t ^ p ^ N ∧
      ∀ t, v (monomial τ (J t) * b t ^ p ^ N) ≤ c ^ normExponent p N * v g := by
  induction N with
  | zero => exact ⟨Unit, inferInstance, fun _ => 0, fun _ => g, by simp [monotone_zero],
      fun _ => by simp [monotone_zero, normExponent]⟩
  | succ N ih =>
    obtain ⟨ι, _, J, b, hg, hb⟩ := ih
    choose a ha1 ha2 using fun t => hO.2 (b t)
    refine ⟨ι × (Fin n → Fin p), inferInstance, fun x => J x.1 + p ^ N • fun i => (x.2 i : ℕ),
      fun x => a x.1 x.2, ?_, ?_⟩
    · rw [Fintype.sum_prod_type]
      simp only [term_eq]
      conv_lhs => rw [hg]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.mul_sum, ← sum_pow_char_pow, ← ha1 t]
    · rintro ⟨t, I⟩
      simp only
      rw [term_eq, map_mul, map_pow]
      have h1 := ha2 t I
      have h2 := hb t
      rw [map_mul, map_pow] at h2
      calc v (monomial τ (J t)) * v (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial τ I * a t I ^ p) ^ p ^ N
          ≤ v (monomial τ (J t)) * (c * v (b t)) ^ p ^ N := by gcongr
        _ = c ^ p ^ N * (v (monomial τ (J t)) * v (b t) ^ p ^ N) := by ring
        _ ≤ c ^ p ^ N * (c ^ normExponent p N * v g) := by gcongr
        _ = c ^ normExponent p (N + 1) * v g := by
          simp only [normExponent, Finset.sum_range_succ]; rw [pow_add]; ring

theorem taylor_bound {k : Type u} [Field k] [Algebra k K] (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    (hT0 : ∀ g, MvPowerSeries.constantCoeff (T g) = g)
    (hT1 : ∀ i, T (τ i) = MvPowerSeries.C (τ i) + MvPowerSeries.X i)
    (c : ℝ≥0) (hc : 1 ≤ c) (hO : IsAdaptedBasis v p τ c) (g : K) (I : Fin n →₀ ℕ) :
    v (MvPowerSeries.coeff I (T g)) * ∏ i, v (τ i) ^ I i ≤ c ^ (2 * I.degree) * v g := by
  obtain ⟨N, hN, he⟩ := exists_bound_nat (p := p) I
  obtain ⟨ι, _, J, b, hg, hb⟩ := exists_decomposition v τ hO N g
  have hTm : ∀ f : Fin n → ℕ, T (monomial τ f) =
      ∏ i, (MvPowerSeries.C (τ i) + MvPowerSeries.X i) ^ f i := by
    intro f; simp [monomial, map_prod, map_pow, hT1]
  have hcoef : MvPowerSeries.coeff I (T g) = ∑ t, MvPowerSeries.coeff I
      (∏ i, (MvPowerSeries.C (τ i) + MvPowerSeries.X i) ^ J t i) * b t ^ p ^ N := by
    conv_lhs => rw [hg]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_mul, map_pow, hTm, coeff_mul_pow_char N _ _ I hN, hT0]
  have hprod : ∏ i, v (τ i) ^ I i = v (monomial τ I) := by simp [monomial, map_prod, map_pow]
  rw [hprod, ← map_mul, hcoef, Finset.sum_mul]
  apply Valuation.map_sum_le
  intro t _
  have h1 := bounded_prod v τ (J t) I
  have h2 := hb t
  calc v (MvPowerSeries.coeff I (∏ i, (MvPowerSeries.C (τ i) + MvPowerSeries.X i) ^ J t i) *
        b t ^ p ^ N * monomial τ I)
      = v (MvPowerSeries.coeff I (∏ i, (MvPowerSeries.C (τ i) + MvPowerSeries.X i) ^ J t i) *
        monomial τ I) * v (b t ^ p ^ N) := by rw [← map_mul]; ring_nf
    _ ≤ v (monomial τ (J t)) * v (b t ^ p ^ N) := by gcongr
    _ = v (monomial τ (J t) * b t ^ p ^ N) := (map_mul _ _ _).symm
    _ ≤ c ^ normExponent p N * v g := h2
    _ ≤ c ^ (2 * I.degree) * v g := by gcongr

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.PowerSeriesBounds
