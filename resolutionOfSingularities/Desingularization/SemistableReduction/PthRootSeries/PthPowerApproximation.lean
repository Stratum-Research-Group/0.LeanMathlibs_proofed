import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.PthRootSeries.RadicialFiberPredicates
import Desingularization.SemistableReduction.PthRootSeries.PthPowerSpans
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.RadicalCoordinates

section
variable {σ : Type} {R : Type u} [CommRing R] {p : ℕ} [hp : Fact p.Prime] [CharP R p]

lemma mvPolynomial_coeff_pow_pow_eq_zero_of_not_dvd (Q : MvPolynomial σ R) (N : ℕ) (I : σ →₀ ℕ)
    (hI : ¬ ∀ m, p ^ N ∣ I m) : MvPolynomial.coeff I (Q ^ p ^ N) = 0 := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum Q, sum_pow_char_pow]
  simp only [MvPolynomial.monomial_pow, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  refine Finset.sum_eq_zero fun K _ => ?_
  rw [if_neg]
  rintro rfl
  exact hI fun m => by simp

lemma coeff_pow_pow_eq_zero_of_not_dvd [DecidableEq σ] (F : MvPowerSeries σ R) (N : ℕ) (I : σ →₀ ℕ)
    (hI : ¬ ∀ m, p ^ N ∣ I m) : coeff I (F ^ p ^ N) = 0 := by
  have h1 : coeff I (F ^ p ^ N) = MvPolynomial.coeff I (trunc' R I (F ^ p ^ N)) := by
    rw [coeff_trunc', if_pos le_rfl]
  rw [h1, ← trunc'_trunc'_pow (n := I) (k := p ^ N) F, coeff_trunc', if_pos le_rfl]
  rw [← MvPolynomial.coe_pow, MvPolynomial.coeff_coe]
  exact mvPolynomial_coeff_pow_pow_eq_zero_of_not_dvd (p := p) (trunc' R I F) N I hI
end

section
variable {K : Type u} [Field K] (v : Valuation K ℝ≥0) {p : ℕ} [hp : Fact p.Prime] {n s : ℕ}
  {t : Fin n → K}

lemma exists_sum_monomial_mul_pow_valuation_sub_lt (hgr : Desingularization.NonarchimedeanAnalysis.IsGradedPBasis v p t s) (g : K) :
    ∃ a : (Desingularization.NonarchimedeanAnalysis.FinBelow n s → Fin p) → K,
      (g ≠ 0 → v (g - ∑ I, (∏ m, t m.1 ^ (I m : ℕ)) * a I ^ p) < v g) ∧
      ∀ J, v ((∏ m, t m.1 ^ (J m : ℕ)) * a J ^ p) ≤ v g := by
  by_cases hg : g = 0
  · refine ⟨0, fun h => absurd hg h, fun J => ?_⟩
    simp [hg, zero_pow hp.out.ne_zero]
  · obtain ⟨a, ha⟩ := hgr.2.2 g hg
    have hS : v (∑ I, (∏ m, t m.1 ^ (I m : ℕ)) * a I ^ p) = v g :=
      Valuation.map_eq_of_sub_lt v (by rwa [Valuation.map_sub_swap])
    exact ⟨a, fun _ => ha, fun J => (hgr.1 a J).trans hS.le⟩

lemma pow_mem_of_one_mem_of_mul_mem (B : Set K) (hB1 : (1 : K) ∈ B) (hBmul : ∀ x y, x ∈ B → y ∈ B → x * y ∈ B) {x : K}
    (hx : x ∈ B) (e : ℕ) : x ^ e ∈ B := by
  induction e with
  | zero => simpa using hB1
  | succ e ih => rw [pow_succ]; exact hBmul _ _ ih hx

lemma exists_sum_mul_pow_pow_add_valuation_lt [CharP K p] (hgr : Desingularization.NonarchimedeanAnalysis.IsGradedPBasis v p t s) (B : Set K) (hB1 : (1 : K) ∈ B)
    (hBmul : ∀ x y, x ∈ B → y ∈ B → x * y ∈ B) (ht : ∀ m : Desingularization.NonarchimedeanAnalysis.FinBelow n s, t m.1 ∈ B) (N : ℕ) (g : K)
    (hg : g ≠ 0) :
    ∃ (ι : Type) (_ : Fintype ι) (u hh : ι → K) (g' : K), (∀ l, u l ∈ B) ∧
      (∀ l, v (u l * hh l ^ p ^ N) ≤ v g) ∧ g = ∑ l, u l * hh l ^ p ^ N + g' ∧ v g' < v g := by
  have hpos : 0 < v g := v.pos_iff.2 hg
  induction N with
  | zero =>
    exact ⟨Unit, inferInstance, fun _ => 1, fun _ => g, 0, fun _ => hB1, fun _ => by simp,
      by simp, by simpa using hpos⟩
  | succ N ih =>
    obtain ⟨ι, _, u, hh, g', hu, hub, hsum, hg'⟩ := ih
    choose a ha hab using fun l => exists_sum_monomial_mul_pow_valuation_sub_lt v hgr (hh l)
    set S : ι → K := fun l => ∑ I, (∏ m, t m.1 ^ (I m : ℕ)) * a l I ^ p with hSdef
    have hmon : ∀ I : Desingularization.NonarchimedeanAnalysis.FinBelow n s → Fin p, (∏ m, t m.1 ^ (I m : ℕ)) ∈ B := fun I =>
      Finset.prod_induction _ (· ∈ B) hBmul hB1 fun m _ => pow_mem_of_one_mem_of_mul_mem B hB1 hBmul (ht m) _
    refine ⟨ι × (Desingularization.NonarchimedeanAnalysis.FinBelow n s → Fin p), inferInstance,
      fun x => u x.1 * (∏ m, t m.1 ^ (x.2 m : ℕ)) ^ p ^ N, fun x => a x.1 x.2,
      ∑ l, u l * (hh l - S l) ^ p ^ N + g', fun x => hBmul _ _ (hu _) (pow_mem_of_one_mem_of_mul_mem B hB1 hBmul (hmon _) _),
      fun x => ?_, ?_, ?_⟩
    · have e : u x.1 * (∏ m, t m.1 ^ (x.2 m : ℕ)) ^ p ^ N * a x.1 x.2 ^ p ^ (N + 1) =
          u x.1 * ((∏ m, t m.1 ^ (x.2 m : ℕ)) * a x.1 x.2 ^ p) ^ p ^ N := by
        rw [mul_pow (∏ m, t m.1 ^ (x.2 m : ℕ)), ← pow_mul, ← pow_succ', mul_assoc]
      rw [e, map_mul, map_pow]
      calc v (u x.1) * v ((∏ m, t m.1 ^ (x.2 m : ℕ)) * a x.1 x.2 ^ p) ^ p ^ N
          ≤ v (u x.1) * v (hh x.1) ^ p ^ N :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le (hab x.1 x.2) _) zero_le
        _ = v (u x.1 * hh x.1 ^ p ^ N) := by rw [map_mul, map_pow]
        _ ≤ v g := hub x.1
    · have hpow : ∀ l, hh l ^ p ^ N = ∑ I, (∏ m, t m.1 ^ (I m : ℕ)) ^ p ^ N * a l I ^ p ^ (N + 1) +
          (hh l - S l) ^ p ^ N := by
        intro l
        have : hh l = S l + (hh l - S l) := by ring
        conv_lhs => rw [this]
        rw [add_pow_char_pow, hSdef, sum_pow_char_pow]
        congr 1
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [mul_pow, ← pow_mul, ← pow_succ']
      rw [Fintype.sum_prod_type]
      conv_lhs => rw [hsum]
      simp_rw [hpow, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      rw [add_assoc]
      congr 1
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun I _ => ?_
      ring
    · refine Valuation.map_add_lt v (Valuation.map_sum_lt v (ne_of_gt hpos) fun l _ => ?_) hg'
      rw [map_mul, map_pow]
      have hN0 : p ^ N ≠ 0 := pow_ne_zero _ hp.out.ne_zero
      by_cases hhl : hh l = 0
      · have hS0 : S l = 0 := by
          refine Finset.sum_eq_zero fun I _ => ?_
          have := hab l I
          rw [hhl, map_zero] at this
          exact (Valuation.zero_iff v).1 (le_antisymm this zero_le)
        rw [hhl, hS0, sub_zero, map_zero, zero_pow hN0, mul_zero]; exact hpos
      · by_cases hu0 : v (u l) = 0
        · rw [hu0, zero_mul]; exact hpos
        · calc v (u l) * v (hh l - S l) ^ p ^ N < v (u l) * v (hh l) ^ p ^ N :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (ha l hhl) zero_le hN0)
                (pos_iff_ne_zero.2 hu0)
            _ = v (u l * hh l ^ p ^ N) := by rw [map_mul, map_pow]
            _ ≤ v g := hub l
end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.RadicalCoordinates
