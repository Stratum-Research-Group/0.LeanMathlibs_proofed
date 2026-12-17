import Desingularization.CompleteValuedFields.VanishesBelowDegree

universe u
namespace Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm
open MvPowerSeries

section
variable {R : Type u} [CommRing R] {n : ℕ}

def IsInBox (p N : ℕ) (I : Fin n →₀ ℕ) : Prop := ∀ i, I i < p ^ N

def CoeffEqOnBox (p N : ℕ) (f g : MvPowerSeries (Fin n) R) : Prop := ∀ I, IsInBox p N I → coeff I f = coeff I g

lemma CoeffEqOnBox.refl (p N : ℕ) (f : MvPowerSeries (Fin n) R) : CoeffEqOnBox p N f f := fun _ _ => rfl

lemma CoeffEqOnBox.symm {p N : ℕ} {f g : MvPowerSeries (Fin n) R} (h : CoeffEqOnBox p N f g) : CoeffEqOnBox p N g f :=
  fun I hI => (h I hI).symm

lemma CoeffEqOnBox.trans {p N : ℕ} {f g h : MvPowerSeries (Fin n) R} (h1 : CoeffEqOnBox p N f g) (h2 : CoeffEqOnBox p N g h) :
    CoeffEqOnBox p N f h := fun I hI => (h1 I hI).trans (h2 I hI)

lemma CoeffEqOnBox.add {p N : ℕ} {f g f' g' : MvPowerSeries (Fin n) R} (h1 : CoeffEqOnBox p N f f') (h2 : CoeffEqOnBox p N g g') :
    CoeffEqOnBox p N (f + g) (f' + g') := fun I hI => by rw [map_add, map_add, h1 I hI, h2 I hI]

lemma CoeffEqOnBox.smul {p N : ℕ} {f f' : MvPowerSeries (Fin n) R} (h1 : CoeffEqOnBox p N f f') (c : R) :
    CoeffEqOnBox p N (c • f) (c • f') := fun I hI => by rw [coeff_smul, coeff_smul, h1 I hI]

lemma CoeffEqOnBox.mono {p N N' : ℕ} (hp : 1 ≤ p) (hN : N ≤ N') {f g : MvPowerSeries (Fin n) R}
    (h : CoeffEqOnBox p N' f g) : CoeffEqOnBox p N f g :=
  fun I hI => h I fun i => lt_of_lt_of_le (hI i) (Nat.pow_le_pow_right hp hN)

lemma IsInBox.of_le {p N : ℕ} {I J : Fin n →₀ ℕ} (hJ : IsInBox p N J) (h : I ≤ J) : IsInBox p N I :=
  fun i => lt_of_le_of_lt (h i) (hJ i)

lemma CoeffEqOnBox.mul {p N : ℕ} {f g f' g' : MvPowerSeries (Fin n) R} (h1 : CoeffEqOnBox p N f f') (h2 : CoeffEqOnBox p N g g') :
    CoeffEqOnBox p N (f * g) (f' * g') := by
  intro I hI
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have h1' : x.1 ≤ I := by rw [← hx]; exact le_self_add
  have h2' : x.2 ≤ I := by rw [← hx]; exact le_add_self
  rw [h1 _ (hI.of_le h1'), h2 _ (hI.of_le h2')]

lemma CoeffEqOnBox.sum {p N : ℕ} {ι : Type*} (s : Finset ι) {f g : ι → MvPowerSeries (Fin n) R}
    (h : ∀ i ∈ s, CoeffEqOnBox p N (f i) (g i)) : CoeffEqOnBox p N (∑ i ∈ s, f i) (∑ i ∈ s, g i) := fun I hI => by
  rw [map_sum, map_sum]; exact Finset.sum_congr rfl fun i hi => h i hi I hI

variable {p : ℕ} [hp : Fact p.Prime] [CharP R p]

lemma coeff_mul_pow_char_pow_of_lt (N : ℕ) (F Q : MvPowerSeries (Fin n) R) (m : Fin n →₀ ℕ)
    (hm : ∀ i, m i < p ^ N) :
    coeff m (F * Q ^ p ^ N) = coeff m F * (constantCoeff Q) ^ p ^ N := by
  classical
  have : ExpChar R p := ExpChar.prime hp.out
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hQ : Q ^ p ^ N = MvPowerSeries.map (iterateFrobenius R p N)
      (MvPowerSeries.expand (p ^ N) (pow_ne_zero N hp0) Q) :=
    (MvPowerSeries.map_iterateFrobenius_expand p hp0 Q N).symm
  rw [coeff_mul, Finset.sum_eq_single (m, 0)]
  · rw [coeff_zero_eq_constantCoeff_apply, map_pow]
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

lemma coeff_prod_pow_eq_zero_of_not_isInBox {D : Fin n → MvPowerSeries (Fin n) R} (hD : ∀ i, constantCoeff (D i) = 0)
    {N : ℕ} (J : Fin n →₀ ℕ) (hJ : ¬ IsInBox p N J) (K : Fin n →₀ ℕ) (hK : IsInBox p N K) :
    coeff K (∏ i, D i ^ J i) = 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, p ^ N ≤ J i := by
    by_contra h; push Not at h; exact hJ h
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hi
  have : D i ^ J i * ∏ x ∈ Finset.univ.erase i, D x ^ J x =
      (D i ^ e * ∏ x ∈ Finset.univ.erase i, D x ^ J x) * D i ^ p ^ N := by rw [he, pow_add]; ring
  rw [this, coeff_mul_pow_char_pow_of_lt N _ _ K hK, hD i, zero_pow (pow_ne_zero _ hp.out.ne_zero), mul_zero]

lemma CoeffEqOnBox.subst {N : ℕ} {D : Fin n → MvPowerSeries (Fin n) R} (hD : ∀ i, constantCoeff (D i) = 0)
    {f g : MvPowerSeries (Fin n) R} (h : CoeffEqOnBox p N f g) : CoeffEqOnBox p N (MvPowerSeries.subst D f) (MvPowerSeries.subst D g) := by
  intro K hK
  rw [← sub_eq_zero, ← map_sub, ← subst_sub (hasSubst_of_constantCoeff_eq_zero hD), coeff_subst (hasSubst_of_constantCoeff_eq_zero hD)]
  refine finsum_eq_zero_of_forall_eq_zero fun J => ?_
  by_cases hJ : IsInBox p N J
  · rw [map_sub, h J hJ, sub_self, zero_smul]
  · rw [finsupp_prod_pow_eq_prod, coeff_prod_pow_eq_zero_of_not_isInBox hD J hJ K hK, smul_zero]

end

end Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm
