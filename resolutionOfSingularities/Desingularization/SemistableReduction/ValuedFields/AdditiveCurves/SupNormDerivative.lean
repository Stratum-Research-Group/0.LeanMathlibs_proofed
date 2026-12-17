import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.NormExponent
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.PowerSeriesBounds

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ}

lemma coeff_single_mul (l : Fin n) (A B : MvPowerSeries (Fin n) K) :
    MvPowerSeries.coeff (Finsupp.single l 1) (A * B) =
      MvPowerSeries.constantCoeff A * MvPowerSeries.coeff (Finsupp.single l 1) B +
      MvPowerSeries.coeff (Finsupp.single l 1) A * MvPowerSeries.constantCoeff B := by
  classical
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  simp [Finset.Nat.antidiagonal_succ]

noncomputable def derivativeInT (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    (hT0 : ∀ g, MvPowerSeries.constantCoeff (T g) = g) (l : Fin n) : Derivation k K K where
  toFun g := MvPowerSeries.coeff (Finsupp.single l 1) (T g)
  map_add' a b := by simp
  map_smul' c a := by
    show MvPowerSeries.coeff _ (T (c • a)) = c • MvPowerSeries.coeff _ (T a)
    rw [map_smul, Algebra.smul_def, Algebra.smul_def, MvPowerSeries.algebraMap_apply,
      MvPowerSeries.coeff_C_mul]
  map_one_eq_zero' := by
    show MvPowerSeries.coeff _ (T 1) = 0
    rw [map_one, MvPowerSeries.coeff_one, if_neg (Finsupp.single_ne_zero.mpr one_ne_zero)]
  leibniz' a b := by
    show MvPowerSeries.coeff _ (T (a * b)) =
      a • MvPowerSeries.coeff _ (T b) + b • MvPowerSeries.coeff _ (T a)
    rw [map_mul, coeff_single_mul, hT0, hT0, smul_eq_mul, smul_eq_mul]
    ring

variable (T : K →ₐ[k] MvPowerSeries (Fin n) K) (hT0 : ∀ g, MvPowerSeries.constantCoeff (T g) = g)

lemma derivative_apply (l : Fin n) (g : K) :
    derivativeInT T hT0 l g = MvPowerSeries.coeff (Finsupp.single l 1) (T g) := rfl

lemma derivative_substitution (τ : Fin n → K) (hT1 : ∀ i, T (τ i) = MvPowerSeries.C (τ i) + MvPowerSeries.X i)
    (l j : Fin n) : derivativeInT T hT0 l (τ j) = if j = l then 1 else 0 := by
  classical
  rw [derivative_apply, hT1, map_add, MvPowerSeries.coeff_C, MvPowerSeries.coeff_X,
    if_neg (Finsupp.single_ne_zero.mpr one_ne_zero), zero_add]
  by_cases h : j = l
  · subst h; simp
  · rw [if_neg, if_neg h]
    intro h'
    have := congrArg (fun f => f l) h'
    simp [h] at this

lemma derivative_pow_char {p : ℕ} [CharP K p] (D : Derivation k K K) (a : K) : D (a ^ p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

def kernelIdeal (D : Derivation k K K) : IntermediateField k K where
  carrier := {x | D x = 0}
  mul_mem' {a b} ha hb := by simp_all [Derivation.leibniz]
  add_mem' {a b} ha hb := by simp_all
  algebraMap_mem' c := by simp
  inv_mem' x hx := by
    by_cases h0 : x = 0
    · simp [h0]
    have h1 : D (x * x⁻¹) = 0 := by rw [mul_inv_cancel₀ h0, Derivation.map_one_eq_zero]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [hx, mul_zero, add_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left h0

lemma mem_ker (D : Derivation k K K) (x : K) : x ∈ kernelIdeal D ↔ D x = 0 := Iff.rfl

noncomputable def localField [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [Fact p.Prime] [CharP K p] : IntermediateField k K :=
  Subfield.toIntermediateField (frobenius K p).fieldRange (fun c => by
    have : CharP k p := (Algebra.charP_iff k K p).mpr inferInstance
    obtain ⟨d, hd⟩ := Desingularization.SemistableReduction.RegularModels.InfinitePerfectField.exists_pow_char k p 1 c
    exact ⟨algebraMap k K d, by rw [frobenius_def, ← map_pow, ← pow_one p, hd]⟩)

lemma mem_pow_char_subfield [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [Fact p.Prime] [CharP K p] (x : K) :
    x ∈ localField (k := k) p ↔ ∃ y, y ^ p = x := by
  simp [localField, Subfield.toIntermediateField, frobenius_def]

def supNorm (Q : MvPowerSeries (Fin n) K) (e : Fin n →₀ ℕ) : Prop :=
  ∀ m, MvPowerSeries.coeff m Q ≠ 0 → m ≤ e

lemma eq_of_le_add {a b e f : Fin n →₀ ℕ} (ha : a ≤ e) (hb : b ≤ f) (h : a + b = e + f) :
    a = e := by
  ext i
  have h1 := ha i; have h2 := hb i
  have h3 := congrArg (fun g => g i) h
  simp only [Finsupp.coe_add, Pi.add_apply] at h3
  omega

lemma sup_mul {A B : MvPowerSeries (Fin n) K} {e f} (hA : supNorm A e) (hB : supNorm B f) :
    supNorm (A * B) (e + f) := by
  classical
  intro m hm
  rw [MvPowerSeries.coeff_mul] at hm
  obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
  rw [← hab]
  exact add_le_add (hA a (left_ne_zero_of_mul hne)) (hB b (right_ne_zero_of_mul hne))

lemma leading_mul {A B : MvPowerSeries (Fin n) K} {e f} (hA : supNorm A e) (hB : supNorm B f) :
    MvPowerSeries.coeff (e + f) (A * B) = MvPowerSeries.coeff e A * MvPowerSeries.coeff f B := by
  classical
  rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single (e, f)]
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    by_contra h
    have ha := hA a (left_ne_zero_of_mul h)
    have hb := hB b (right_ne_zero_of_mul h)
    have h1 := eq_of_le_add ha hb hab
    have h2 : b = f := by
      subst h1; ext i; have := congrArg (fun g => g i) hab; simp only [Finsupp.coe_add,
        Pi.add_apply] at this; omega
    exact hne (Prod.ext h1 h2)
  · intro h; exfalso; apply h; simp

lemma sup_one : supNorm (1 : MvPowerSeries (Fin n) K) 0 := by
  classical
  intro m hm; rw [MvPowerSeries.coeff_one] at hm; split_ifs at hm with h
  · rw [h]
  · exact absurd rfl hm

lemma sup_linearCombination (a : K) (i : Fin n) :
    supNorm (MvPowerSeries.C a + MvPowerSeries.X i) (Finsupp.single i 1) := by
  classical
  intro m hm
  rw [map_add, MvPowerSeries.coeff_C, MvPowerSeries.coeff_X] at hm
  by_cases h0 : m = 0
  · rw [h0]; exact zero_le
  · rw [if_neg h0, zero_add] at hm
    split_ifs at hm with h1
    · rw [h1]
    · exact absurd rfl hm

lemma leading_linearCombination (a : K) (i : Fin n) :
    MvPowerSeries.coeff (Finsupp.single i 1) (MvPowerSeries.C a + MvPowerSeries.X i) = 1 := by
  classical
  rw [map_add, MvPowerSeries.coeff_C, MvPowerSeries.coeff_X,
    if_neg (Finsupp.single_ne_zero.mpr one_ne_zero)]
  simp

lemma sup_leading_pow {A : MvPowerSeries (Fin n) K} {e} (hA : supNorm A e) (ht : MvPowerSeries.coeff e A = 1)
    (j : ℕ) : supNorm (A ^ j) (j • e) ∧ MvPowerSeries.coeff (j • e) (A ^ j) = 1 := by
  classical
  induction j with
  | zero => simp only [pow_zero, zero_smul]; exact ⟨sup_one, by simp⟩
  | succ j ih =>
    rw [pow_succ, succ_nsmul]
    exact ⟨sup_mul ih.1 hA, by rw [leading_mul ih.1 hA, ih.2, ht, one_mul]⟩

noncomputable def toField (J : Fin n → ℕ) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm J

lemma sup_leading_prod (τ : Fin n → K) (J : Fin n → ℕ) :
    supNorm (∏ i, (MvPowerSeries.C (τ i) + MvPowerSeries.X i) ^ J i) (toField J) ∧
    MvPowerSeries.coeff (toField J) (∏ i, (MvPowerSeries.C (τ i) + MvPowerSeries.X i) ^ J i) = 1 := by
  classical
  have key : ∀ s : Finset (Fin n),
      supNorm (∏ i ∈ s, (MvPowerSeries.C (τ i) + MvPowerSeries.X i) ^ J i)
        (∑ i ∈ s, J i • Finsupp.single i 1) ∧
      MvPowerSeries.coeff (∑ i ∈ s, J i • Finsupp.single i 1)
        (∏ i ∈ s, (MvPowerSeries.C (τ i) + MvPowerSeries.X i) ^ J i) = 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty, Finset.sum_empty]; exact ⟨sup_one, by simp⟩
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have hp := sup_leading_pow (sup_linearCombination (τ a) a) (leading_linearCombination (τ a) a) (J a)
      exact ⟨sup_mul hp.1 ih.1, by rw [leading_mul hp.1 ih.1, hp.2, ih.2, one_mul]⟩
  have hJ : (∑ i, J i • Finsupp.single i 1 : Fin n →₀ ℕ) = toField J := by
    ext j; simp [toField, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [← hJ]; exact key Finset.univ

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.PowerSeriesBounds
