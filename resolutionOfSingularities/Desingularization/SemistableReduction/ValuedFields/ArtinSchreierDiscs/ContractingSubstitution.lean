import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.RootCharts
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ThickeningInverse

section
variable {σ : Type} {R : Type u} [CommRing R]

def integerRing (n : ℕ) (h : MvPowerSeries σ R) : Prop := ∀ I : σ →₀ ℕ, I.degree < n → coeff I h = 0

lemma integerRing.zero_fun (n : ℕ) : integerRing n (0 : MvPowerSeries σ R) := fun _ _ => by simp

lemma integerRing.add {n : ℕ} {f g : MvPowerSeries σ R} (hf : integerRing n f) (hg : integerRing n g) : integerRing n (f + g) :=
  fun I hI => by rw [map_add, hf I hI, hg I hI, add_zero]

lemma integerRing.neg {n : ℕ} {f : MvPowerSeries σ R} (hf : integerRing n f) : integerRing n (-f) :=
  fun I hI => by rw [map_neg, hf I hI, neg_zero]

lemma integerRing.sub {n : ℕ} {f g : MvPowerSeries σ R} (hf : integerRing n f) (hg : integerRing n g) : integerRing n (f - g) :=
  fun I hI => by rw [map_sub, hf I hI, hg I hI, sub_zero]

lemma integerRing.mono {m n : ℕ} {f : MvPowerSeries σ R} (hf : integerRing n f) (h : m ≤ n) : integerRing m f :=
  fun I hI => hf I (lt_of_lt_of_le hI h)

lemma integerRing.zero_left (f : MvPowerSeries σ R) : integerRing 0 f := fun _ hI => absurd hI (Nat.not_lt_zero _)

lemma integerRing.mul {a b : ℕ} {f g : MvPowerSeries σ R} (hf : integerRing a f) (hg : integerRing b g) : integerRing (a + b) (f * g) := by
  classical
  intro I hI
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨J, K⟩ hJK
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hJK
  have hd : J.degree + K.degree = I.degree := by rw [← hJK, map_add]
  by_cases hJ : J.degree < a
  · simp [hf J hJ]
  · have : K.degree < b := by omega
    simp [hg K this]

lemma integerRing.pow {a : ℕ} {f : MvPowerSeries σ R} (hf : integerRing a f) (k : ℕ) : integerRing (a * k) (f ^ k) := by
  induction k with
  | zero => exact integerRing.zero_left _
  | succ k ih => rw [pow_succ, mul_add, mul_one]; exact ih.mul hf

lemma integerRing.sum {ι : Type*} (s : Finset ι) {n : ℕ} (f : ι → MvPowerSeries σ R) (h : ∀ i ∈ s, integerRing n (f i)) :
    integerRing n (∑ i ∈ s, f i) := fun I hI => by
  rw [map_sum]; exact Finset.sum_eq_zero fun i hi => h i hi I hI

lemma integerRing.prod {ι : Type*} (s : Finset ι) (n : ι → ℕ) (f : ι → MvPowerSeries σ R)
    (h : ∀ i ∈ s, integerRing (n i) (f i)) : integerRing (∑ i ∈ s, n i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact integerRing.zero_left _
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma gaussNorm_eq_one_iff {f : MvPowerSeries σ R} : integerRing 1 f ↔ constantCoeff f = 0 := by
  constructor
  · intro h; rw [← coeff_zero_eq_constantCoeff_apply]; exact h 0 (by simp)
  · intro h I hI
    have : I = 0 := by
      have h0 : I.degree = 0 := by omega
      ext m
      have : I m ≤ I.degree := by
        rw [Finsupp.degree]
        by_cases hm : m ∈ I.support
        · exact Finset.single_le_sum (f := fun x => I x) (fun _ _ => Nat.zero_le _) hm
        · simp [Finsupp.notMem_support_iff.1 hm]
      simp; omega
    rw [this, coeff_zero_eq_constantCoeff_apply, h]

lemma gaussNorm_X (m : σ) : integerRing 1 (X m : MvPowerSeries σ R) := gaussNorm_eq_one_iff.2 (by simp)

lemma eq_of_bigO {f g : MvPowerSeries σ R} (h : ∀ n, integerRing n (f - g)) : f = g := by
  ext I
  have := h (I.degree + 1) I (Nat.lt_succ_self _)
  rwa [map_sub, sub_eq_zero] at this

end

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {R : Type u} [CommRing R]

noncomputable def update (i : σ) (y : MvPowerSeries σ R) : σ → MvPowerSeries σ R :=
  fun m => if m = i then y else X m

lemma update_C {i : σ} {y : MvPowerSeries σ R} (hy : constantCoeff y = 0) :
    ∀ m, constantCoeff (update i y m) = 0 := by
  intro m; unfold update; split_ifs <;> simp [hy]

lemma hasseSchmidt_update {i : σ} {y : MvPowerSeries σ R} (hy : constantCoeff y = 0) : HasSubst (update i y) :=
  hasSubst_of_constantCoeff_zero (update_C hy)

lemma gaussNorm_subst_sub_le_one {a a' : σ → MvPowerSeries σ R} (ha : HasSubst a) (ha' : HasSubst a')
    (u : MvPowerSeries σ R) (N : ℕ)
    (h : ∀ d : σ →₀ ℕ, coeff d u ≠ 0 →
      integerRing N ((d.prod fun s e => a s ^ e) - d.prod fun s e => a' s ^ e)) :
    integerRing N (subst a u - subst a' u) := by
  intro I hI
  rw [map_sub, coeff_subst ha, coeff_subst ha',
    ← finsum_sub_distrib (coeff_subst_finite ha u I) (coeff_subst_finite ha' u I)]
  apply finsum_eq_zero_of_forall_eq_zero
  intro d
  by_cases hd : coeff d u = 0
  · simp [hd]
  · rw [← smul_sub, ← map_sub, h d hd I hI, smul_zero]

lemma prod_update (i : σ) (y : MvPowerSeries σ R) (d : σ →₀ ℕ) :
    (d.prod fun s e => update i y s ^ e) =
      y ^ d i * ∏ s ∈ Finset.univ.erase i, (X s : MvPowerSeries σ R) ^ d s := by
  rw [Finsupp.prod_fintype _ _ (fun s => pow_zero _), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp [update]
  · apply Finset.prod_congr rfl; intro s hs; simp [update, Finset.ne_of_mem_erase hs]

lemma bigO_pow_sub {n : ℕ} {y y' : MvPowerSeries σ R} (hy : integerRing 1 y) (hy' : integerRing 1 y') (h : integerRing n (y - y'))
    (k : ℕ) : integerRing (n + (k - 1)) (y ^ k - y' ^ k) := by
  rw [← geom_sum₂_mul y y' k, add_comm]
  apply integerRing.mul _ h
  apply integerRing.sum; intro j hj
  rw [Finset.mem_range] at hj
  exact ((hy.pow j).mul (hy'.pow (k - 1 - j))).mono (by simp only [one_mul]; omega)

lemma contracting (i : σ) (u : MvPowerSeries σ R)
    (hu : ∀ d : σ →₀ ℕ, coeff d u ≠ 0 → 1 ≤ d i → 2 ≤ d.degree)
    {y y' : MvPowerSeries σ R} (hy : constantCoeff y = 0) (hy' : constantCoeff y' = 0) {n : ℕ}
    (h : integerRing n (y - y')) : integerRing (n + 1) (subst (update i y) u - subst (update i y') u) := by
  apply gaussNorm_subst_sub_le_one (hasseSchmidt_update hy) (hasseSchmidt_update hy') u
  intro d hd
  rw [prod_update, prod_update, ← sub_mul]
  by_cases hdi : d i = 0
  · rw [hdi, pow_zero, pow_zero, sub_self, zero_mul]; exact integerRing.zero_fun _
  · have h2 := hu d hd (Nat.one_le_iff_ne_zero.2 hdi)
    have hX : integerRing (∑ s ∈ Finset.univ.erase i, d s)
        (∏ s ∈ Finset.univ.erase i, (X s : MvPowerSeries σ R) ^ d s) :=
      integerRing.prod _ _ _ (fun s _ => by simpa using (gaussNorm_X (R := R) s).pow (d s))
    have hdeg : d.degree = d i + ∑ s ∈ Finset.univ.erase i, d s := by
      rw [Finsupp.degree_eq_sum, Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact ((bigO_pow_sub (gaussNorm_eq_one_iff.2 hy) (gaussNorm_eq_one_iff.2 hy') h (d i)).mul hX).mono (by omega)

end

section
variable {σ : Type} [Fintype σ] {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma isIntegral_mul {f g : MvPowerSeries σ P} (hf : ∀ I, ‖coeff I f‖ ≤ 1) (hg : ∀ I, ‖coeff I g‖ ≤ 1) :
    ∀ I, ‖coeff I (f * g)‖ ≤ 1 := by
  classical
  intro I
  rw [coeff_mul]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro p _
  rw [norm_mul]
  calc ‖coeff p.1 f‖ * ‖coeff p.2 g‖ ≤ 1 * 1 :=
        mul_le_mul (hf _) (hg _) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma isIntegral_one : ∀ I, ‖coeff I (1 : MvPowerSeries σ P)‖ ≤ 1 := by
  classical
  intro I; rw [coeff_one]; split_ifs <;> simp

lemma isIntegral_pow {f : MvPowerSeries σ P} (hf : ∀ I, ‖coeff I f‖ ≤ 1) (k : ℕ) :
    ∀ I, ‖coeff I (f ^ k)‖ ≤ 1 := by
  induction k with
  | zero => simpa using isIntegral_one
  | succ k ih => rw [pow_succ]; exact isIntegral_mul ih hf

lemma isIntegral_finprod {a : σ → MvPowerSeries σ P} (ha : ∀ s I, ‖coeff I (a s)‖ ≤ 1) (d : σ →₀ ℕ) :
    ∀ I, ‖coeff I (d.prod fun s e => a s ^ e)‖ ≤ 1 := by
  unfold Finsupp.prod
  exact Finset.prod_induction _ (fun x : MvPowerSeries σ P => ∀ I, ‖coeff I x‖ ≤ 1)
    (fun x y hx hy => isIntegral_mul hx hy) isIntegral_one (fun s _ => isIntegral_pow (ha s) _)

lemma norm_coeff_subst_le {a : σ → MvPowerSeries σ P} (ha0 : ∀ s, constantCoeff (a s) = 0)
    (ha1 : ∀ s I, ‖coeff I (a s)‖ ≤ 1) {f : MvPowerSeries σ P} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ I, ‖coeff I f‖ ≤ B) (e : σ →₀ ℕ) : ‖coeff e (subst a f)‖ ≤ B := by
  have ha : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  rw [coeff_subst ha, finsum_eq_sum _ (coeff_subst_finite ha f e)]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB
  intro d _
  rw [smul_eq_mul, norm_mul]
  calc _ ≤ B * 1 := mul_le_mul (hf d) (isIntegral_finprod ha1 d e) (norm_nonneg _) hB
    _ = B := mul_one B

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ThickeningInverse
