import Desingularization.SemistableReduction.LevelSubgroups.AnalyticFrames
import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.CompleteValuedFields.UltrametricSeminorm
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.AnalyticFrameExtension
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {σ : Type*} {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]

lemma coeff_pow_prime_pow_eq_zero_of_not_dvd (f : MvPowerSeries σ R) (N : ℕ) {L : σ →₀ ℕ} {i : σ}
    (h : ¬ p ^ N ∣ L i) : coeff L (f ^ p ^ N) = 0 := by
  rw [← map_iterateFrobenius_expand p (Fact.out : p.Prime).ne_zero f N, coeff_map,
    coeff_expand_of_not_dvd _ _ _ h, map_zero]

lemma coeff_prime_pow_smul_pow_prime_pow (f : MvPowerSeries σ R) (N : ℕ) (M : σ →₀ ℕ) :
    coeff (p ^ N • M) (f ^ p ^ N) = (coeff M f) ^ p ^ N := by
  rw [← map_iterateFrobenius_expand p (Fact.out : p.Prime).ne_zero f N, coeff_map,
    coeff_expand_smul, iterateFrobenius_def]

lemma eq_C_constantCoeff_of_forall_exists_pow_eq {x : MvPowerSeries σ R} (h : ∀ N : ℕ, ∃ y : MvPowerSeries σ R, y ^ p ^ N = x) :
    x = C (constantCoeff x) := by
  classical
  ext L
  rw [coeff_C]
  split_ifs with hL
  · subst hL; simp
  · obtain ⟨i, hi⟩ : ∃ i, L i ≠ 0 := by
      by_contra hc; push Not at hc; exact hL (Finsupp.ext hc)
    obtain ⟨y, rfl⟩ := h (L i)
    apply coeff_pow_prime_pow_eq_zero_of_not_dvd y (L i) (i := i)
    intro hd
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hi) hd)
      (not_le.2 (Nat.lt_pow_self (Fact.out : p.Prime).one_lt))

end

section
variable {σ : Type} {R : Type u} [CommRing R] (S : Set σ)

lemma supported_mul {f g : MvPowerSeries σ R} (hf : Desingularization.NonarchimedeanAnalysis.VarsSubset S f) (hg : Desingularization.NonarchimedeanAnalysis.VarsSubset S g) : Desingularization.NonarchimedeanAnalysis.VarsSubset S (f * g) := by
  classical
  intro I hI m hm
  rw [coeff_mul] at hI
  obtain ⟨q, hq, hq0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hI
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  have h1 : coeff q.1 f ≠ 0 := left_ne_zero_of_mul hq0
  have h2 : coeff q.2 g ≠ 0 := right_ne_zero_of_mul hq0
  rw [← hq, Finsupp.mem_support_iff, Finsupp.add_apply] at hm
  by_cases hm1 : q.1 m = 0
  · rw [hm1, zero_add] at hm
    exact hg _ h2 m (Finsupp.mem_support_iff.2 hm)
  · exact hf _ h1 m (Finsupp.mem_support_iff.2 hm1)

lemma supported_one : Desingularization.NonarchimedeanAnalysis.VarsSubset S (1 : MvPowerSeries σ R) := by
  classical
  intro I hI m hm
  rw [coeff_one] at hI
  split_ifs at hI with h
  · subst h; simp at hm
  · exact absurd rfl hI

lemma supported_C (c : R) : Desingularization.NonarchimedeanAnalysis.VarsSubset S (C c : MvPowerSeries σ R) := by
  classical
  intro I hI m hm
  rw [coeff_C] at hI
  split_ifs at hI with h
  · subst h; simp at hm
  · exact absurd rfl hI

lemma supported_X {m : σ} (hm : m ∈ S) : Desingularization.NonarchimedeanAnalysis.VarsSubset S (X m : MvPowerSeries σ R) := by
  classical
  intro I hI m' hm'
  rw [coeff_X] at hI
  split_ifs at hI with h
  · subst h; rw [Finsupp.mem_support_iff, Finsupp.single_apply] at hm'
    split_ifs at hm' with h'
    · exact h' ▸ hm
    · exact absurd rfl hm'
  · exact absurd rfl hI

lemma supported_add {f g : MvPowerSeries σ R} (hf : Desingularization.NonarchimedeanAnalysis.VarsSubset S f) (hg : Desingularization.NonarchimedeanAnalysis.VarsSubset S g) : Desingularization.NonarchimedeanAnalysis.VarsSubset S (f + g) := by
  intro I hI m hm
  rw [map_add] at hI
  by_cases h : coeff I f = 0
  · rw [h, zero_add] at hI; exact hg I hI m hm
  · exact hf I h m hm

lemma supported_pow {f : MvPowerSeries σ R} (hf : Desingularization.NonarchimedeanAnalysis.VarsSubset S f) (n : ℕ) : Desingularization.NonarchimedeanAnalysis.VarsSubset S (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact supported_one S
  | succ n ih => rw [pow_succ]; exact supported_mul S ih hf

lemma supported_prod {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries σ R) (h : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.VarsSubset S (f i)) :
    Desingularization.NonarchimedeanAnalysis.VarsSubset S (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact supported_one S
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact supported_mul S (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma coeff_mul_eq_zero_of_supported {B f : MvPowerSeries σ R} (hB : Desingularization.NonarchimedeanAnalysis.VarsSubset S B) (L : σ →₀ ℕ)
    (hf : ∀ M, M ≤ L → (∀ i, i ∉ S → M i = L i) → coeff M f = 0) : coeff L (B * f) = 0 := by
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  by_cases h1 : coeff q.1 B = 0
  · rw [h1, zero_mul]
  · rw [hf q.2 (by rw [← hq]; exact le_add_self) (fun i hi => ?_), mul_zero]
    have : q.1 i = 0 := by
      by_contra hne
      exact hi (hB _ h1 i (Finsupp.mem_support_iff.2 hne))
    rw [← hq, Finsupp.add_apply, this, zero_add]

end
end Desingularization.SemistableReduction.AnalyticFrames.AnalyticFrameExtension

namespace Desingularization.SemistableReduction.AnalyticFrames.AnalyticFrameExtension
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {p : ℕ} [Fact p.Prime] {σ : Type} {R : Type u} [CommRing R] [CharP R p]

lemma coeff_prime_smul_pow_prime (f : MvPowerSeries σ R) (M : σ →₀ ℕ) :
    coeff (p • M) (f ^ p) = (coeff M f) ^ p := by
  have := coeff_prime_pow_smul_pow_prime_pow (p := p) f 1 M
  simpa only [pow_one] using this

lemma exists_forall_lt_prime_pow (L : σ →₀ ℕ) : ∃ N : ℕ, ∀ i, L i < p ^ N := by
  classical
  refine ⟨L.support.sup L, fun i => ?_⟩
  refine lt_of_le_of_lt ?_ (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
  by_cases hi : i ∈ L.support
  · exact Finset.le_sup (f := L) hi
  · rw [Finsupp.notMem_support_iff.1 hi]; exact Nat.zero_le _

lemma forall_supported_of_supported_pBasis {F : Type*} [CommRing F] (S : Set σ) (T : F →+* MvPowerSeries σ R)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → F) (hu : ∀ i, Desingularization.NonarchimedeanAnalysis.VarsSubset S (T (u i))) (Z : Set F)
    (hZ : ∀ x ∈ Z, ∃ a : (ι → Fin p) → F, (∀ I, a I ∈ Z) ∧ x = ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p) :
    ∀ x ∈ Z, Desingularization.NonarchimedeanAnalysis.VarsSubset S (T x) := by
  classical
  have hp1 := (Fact.out : p.Prime).one_lt
  have key : ∀ N : ℕ, ∀ x ∈ Z, ∀ L : σ →₀ ℕ, (∀ i, L i < p ^ N) → (∃ i, i ∉ S ∧ L i ≠ 0) →
      coeff L (T x) = 0 := by
    intro N
    induction N with
    | zero =>
      intro x _ L hL ⟨i, _, hi⟩
      exact absurd (by simpa using hL i) hi
    | succ N ih =>
      intro x hx L hL ⟨i0, hi0S, hi0⟩
      obtain ⟨a, ha, hxa⟩ := hZ x hx
      rw [hxa, map_sum, map_sum]
      refine Finset.sum_eq_zero fun I _ => ?_
      rw [map_mul, map_pow]
      have hB : Desingularization.NonarchimedeanAnalysis.VarsSubset S (T (∏ m, u m ^ (I m : ℕ))) := by
        rw [map_prod]
        exact supported_prod S _ _ fun m _ => by rw [map_pow]; exact supported_pow S (hu m) _
      refine coeff_mul_eq_zero_of_supported S hB L fun M hML hMS => ?_
      by_cases hd : ∀ i, p ∣ M i
      · set M' : σ →₀ ℕ := Finsupp.mapRange (fun e => e / p) (by simp) M with hM'
        have hMM : M = p • M' := by
          ext i; simp [hM', Nat.mul_div_cancel' (hd i)]
        rw [hMM, coeff_prime_smul_pow_prime]
        have : coeff M' (T (a I)) = 0 := by
          refine ih (a I) (ha I) M' (fun i => ?_) ⟨i0, hi0S, ?_⟩
          · have h1 : p * M' i < p ^ N * p := by
              have := (hML i).trans_lt (hL i)
              rw [hMM, Finsupp.smul_apply, smul_eq_mul] at this
              rwa [pow_succ] at this
            rw [mul_comm] at h1
            exact lt_of_mul_lt_mul_right h1 (Nat.zero_le _)
          · intro h0
            have := hMS i0 hi0S
            rw [hMM, Finsupp.smul_apply, h0, smul_zero] at this
            exact hi0 this.symm
        rw [this, zero_pow (Fact.out : p.Prime).ne_zero]
      · push Not at hd
        obtain ⟨i, hi⟩ := hd
        have := coeff_pow_prime_pow_eq_zero_of_not_dvd (p := p) (T (a I)) 1 (L := M) (i := i) (by simpa using hi)
        simpa only [pow_one] using this
  intro x hx I hI m hm
  by_contra hmS
  obtain ⟨N, hN⟩ := exists_forall_lt_prime_pow (p := p) I
  exact hI (key N x hx I hN ⟨m, hmS, Finsupp.mem_support_iff.1 hm⟩)

lemma ringHom_eq_C_constantCoeff_of_forall_exists_pow_eq {F : Type*} [CommRing F] (T : F →+* MvPowerSeries σ R) {x : F}
    (h : ∀ N : ℕ, ∃ y : F, y ^ p ^ N = x) : T x = C (constantCoeff (T x)) :=
  eq_C_constantCoeff_of_forall_exists_pow_eq (p := p) fun N => by
    obtain ⟨y, hy⟩ := h N; exact ⟨T y, by rw [← map_pow, hy]⟩

end
end Desingularization.SemistableReduction.AnalyticFrames.AnalyticFrameExtension
