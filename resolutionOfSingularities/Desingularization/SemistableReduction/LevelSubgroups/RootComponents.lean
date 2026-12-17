import Desingularization.SemistableReduction.LevelSubgroups.MonomialProductIdentities
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.AnalyticFrameExtension
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] {R : Type u} [NormedField R]
  [CharP R p]

noncomputable def residueExponent {q : ℕ} (J : σ → Fin q) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (J i : ℕ)

lemma residueExponent_apply {q : ℕ} (J : σ → Fin q) (i : σ) : residueExponent J i = J i := by simp [residueExponent]

noncomputable def rootComponent (q : ℕ) (root : R → R) (f : MvPowerSeries σ R) {q' : ℕ} (J : σ → Fin q') :
    MvPowerSeries σ R := fun K => root (coeff (residueExponent J + q • K) f)

lemma forall_exists_pow_prime_pow_eq (hroot : ∀ x : R, ∃ y, y ^ p = x) (N : ℕ) : ∀ x : R, ∃ y, y ^ p ^ N = x := by
  induction N with
  | zero => exact fun x => ⟨x, by simp⟩
  | succ N ih =>
    intro x
    obtain ⟨y, rfl⟩ := ih x
    obtain ⟨z, rfl⟩ := hroot y
    exact ⟨z, by rw [pow_succ', pow_mul]⟩

lemma eq_sum_monomial_mul_rootComponent_pow (N : ℕ) (root : R → R) (hroot : ∀ x, root x ^ p ^ N = x) (f : MvPowerSeries σ R) :
    f = ∑ J : σ → Fin (p ^ N), monomial (residueExponent J) 1 * rootComponent (p ^ N) root f J ^ p ^ N := by
  have hq : 0 < p ^ N := pow_pos (Fact.out : p.Prime).pos N
  ext L
  rw [map_sum]
  let J₀ : σ → Fin (p ^ N) := fun i => ⟨L i % p ^ N, Nat.mod_lt _ hq⟩
  rw [Finset.sum_eq_single J₀]
  · have hle : residueExponent J₀ ≤ L := Finsupp.le_def.2 fun i => by
      rw [residueExponent_apply]; exact Nat.mod_le _ _
    rw [coeff_monomial_mul, if_pos hle, one_mul]
    set K₀ : σ →₀ ℕ := Finsupp.mapRange (fun e => e / p ^ N) (by simp) L with hK₀
    have hK : L - residueExponent J₀ = p ^ N • K₀ := by
      ext i
      rw [Finsupp.coe_tsub, Pi.sub_apply, residueExponent_apply, Finsupp.smul_apply, smul_eq_mul, hK₀,
        Finsupp.mapRange_apply]
      have := Nat.div_add_mod (L i) (p ^ N)
      simp only [J₀]
      omega
    rw [hK, coeff_prime_pow_smul_pow_prime_pow]
    show coeff L f = root (coeff (residueExponent J₀ + p ^ N • K₀) f) ^ p ^ N
    rw [hroot, ← hK, add_tsub_cancel_of_le hle]
  · intro J _ hJ
    rw [coeff_monomial_mul]
    split_ifs with hle
    · obtain ⟨i, hi⟩ : ∃ i, J i ≠ J₀ i := by
        by_contra hc; push Not at hc; exact hJ (funext hc)
      rw [one_mul]
      apply coeff_pow_prime_pow_eq_zero_of_not_dvd (p := p) _ N (i := i)
      rintro ⟨c, hc⟩
      apply hi
      have h1 := Finsupp.le_def.1 hle i
      rw [residueExponent_apply] at h1
      rw [Finsupp.coe_tsub, Pi.sub_apply, residueExponent_apply] at hc
      have h2 : L i = J i + p ^ N * c := by
        generalize p ^ N * c = t at hc; omega
      ext
      simp only [J₀]
      rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (J i).2]
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

lemma norm_le_max_one_of_pow_eq {q : ℕ} (hq : q ≠ 0) {x y : R} (h : y ^ q = x) : ‖y‖ ≤ max 1 ‖x‖ := by
  by_cases hy : ‖y‖ ≤ 1
  · exact hy.trans (le_max_left _ _)
  · push Not at hy
    rw [← h, norm_pow]
    exact (le_self_pow₀ hy.le hq).trans (le_max_right _ _)

lemma isBoundedCoeff_rootComponent {q : ℕ} (hq : q ≠ 0) (root : R → R) (hroot : ∀ x, root x ^ q = x) {f : MvPowerSeries σ R}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) {q' : ℕ} (J : σ → Fin q') : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (rootComponent q root f J) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨max 1 C, fun K => ?_⟩
  rw [coeff_apply]
  exact (norm_le_max_one_of_pow_eq hq (hroot _)).trans (max_le_max le_rfl (hC _))

lemma isBoundedCoeff_monomial (J : σ →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (monomial J (1 : R)) := by
  classical
  refine ⟨1, fun K => ?_⟩
  rw [coeff_monomial]; split_ifs <;> simp

end
end Desingularization.SemistableReduction.AnalyticFrames.AnalyticFrameExtension

namespace Desingularization.SemistableReduction.AnalyticFrames.AnalyticFrameExtension
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] {R : Type u} [NormedField R]
  [CharP R p]

lemma coeff_hasseDeriv (I M : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    coeff M (Desingularization.SemistableReduction.AffinoidFrames.hasseDeriv I f) = (∏ s, (((M s + I s).choose (I s) : ℕ) : R)) * coeff (M + I) f := rfl

lemma hasseDeriv_sum {ι : Type*} (s : Finset ι) (I : σ →₀ ℕ) (f : ι → MvPowerSeries σ R) :
    Desingularization.SemistableReduction.AffinoidFrames.hasseDeriv I (∑ i ∈ s, f i) = ∑ i ∈ s, Desingularization.SemistableReduction.AffinoidFrames.hasseDeriv I (f i) := by
  ext M
  rw [coeff_hasseDeriv, map_sum, map_sum, Finset.mul_sum]
  rfl

lemma hasseDeriv_monomial_mul_pow_prime_pow (N : ℕ) (J L : σ →₀ ℕ) (hL : ∀ s, L s < p ^ N) (g : MvPowerSeries σ R) :
    Desingularization.SemistableReduction.AffinoidFrames.hasseDeriv L (monomial J 1 * g ^ p ^ N) = if L ≤ J then
      C (∏ s, (((J s).choose (L s) : ℕ) : R)) * (monomial (J - L) 1 * g ^ p ^ N) else 0 := by
  ext M
  rw [coeff_hasseDeriv, coeff_monomial_mul, one_mul]
  by_cases hA : L ≤ J
  · rw [if_pos hA, coeff_C_mul, coeff_monomial_mul, one_mul]
    have hA' := Finsupp.le_def.1 hA
    by_cases hB : J ≤ M + L
    · have hB' := Finsupp.le_def.1 hB
      simp only [Finsupp.coe_add, Pi.add_apply] at hB'
      have hle : J - L ≤ M := Finsupp.le_def.2 fun s => by
        have := hB' s; have := hA' s
        simp only [Finsupp.coe_tsub, Pi.sub_apply]; omega
      rw [if_pos hB, if_pos hle]
      have hD : M + L - J = M - (J - L) := by
        ext s
        have := hA' s
        simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_add, Pi.add_apply]
        omega
      rw [hD]
      by_cases hd : ∀ s, p ^ N ∣ (M - (J - L)) s
      · congr 1
        refine Finset.prod_congr rfl fun s _ => ?_
        obtain ⟨c, hc⟩ := hd s
        have h1 := hA' s
        have h2 := hB' s
        simp only [Finsupp.coe_tsub, Pi.sub_apply] at hc
        have : M s + L s = J s + p ^ N * c := by
          generalize p ^ N * c = t at hc; omega
        rw [this, cast_choose_add_prime_pow_mul N _ _ _ (hL s)]
      · push Not at hd
        obtain ⟨s, hs⟩ := hd
        rw [coeff_pow_prime_pow_eq_zero_of_not_dvd (p := p) g N (i := s) hs, mul_zero, mul_zero]
    · have hle : ¬ J - L ≤ M := fun h => hB (Finsupp.le_def.2 fun s => by
        have := Finsupp.le_def.1 h s; have := hA' s
        simp only [Finsupp.coe_tsub, Pi.sub_apply] at *
        simp only [Finsupp.coe_add, Pi.add_apply]; omega)
      rw [if_neg hB, if_neg hle, mul_zero, mul_zero]
  · rw [if_neg hA, coeff_zero]
    obtain ⟨s₀, hs₀⟩ : ∃ s, J s < L s := by
      by_contra hc; push Not at hc; exact hA (Finsupp.le_def.2 hc)
    by_cases hB : J ≤ M + L
    · rw [if_pos hB]
      by_cases hd : ∀ s, p ^ N ∣ (M + L - J) s
      · obtain ⟨c, hc⟩ := hd s₀
        have h1 := Finsupp.le_def.1 hB s₀
        simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_add, Pi.add_apply] at hc h1
        have : M s₀ + L s₀ = J s₀ + p ^ N * c := by
          generalize p ^ N * c = t at hc; omega
        rw [Finset.prod_eq_zero (Finset.mem_univ s₀), zero_mul]
        rw [this, cast_choose_add_prime_pow_mul N _ _ _ (hL s₀), Nat.choose_eq_zero_of_lt hs₀, Nat.cast_zero]
      · push Not at hd
        obtain ⟨s, hs⟩ := hd
        rw [coeff_pow_prime_pow_eq_zero_of_not_dvd (p := p) g N (i := s) hs, mul_zero]
    · rw [if_neg hB, mul_zero]

end
end Desingularization.SemistableReduction.AnalyticFrames.AnalyticFrameExtension
