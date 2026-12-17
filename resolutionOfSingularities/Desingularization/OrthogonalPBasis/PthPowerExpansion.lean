import Desingularization.CompleteValuedFields.NonarchimedeanPBasisDefs

open MvPowerSeries

universe u
namespace Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap
open Desingularization.NonarchimedeanAnalysis (IsOrthonormalPBasis)

section
variable {n : ℕ} {R : Type u} [CommRing R]

def CoeffEqBelowPow (p N : ℕ) (f g : MvPowerSeries (Fin n) R) : Prop :=
  ∀ I : Fin n →₀ ℕ, (∀ s, I s < p ^ N) → coeff I f = coeff I g

variable {p : ℕ}

lemma CoeffEqBelowPow.refl (N : ℕ) (f : MvPowerSeries (Fin n) R) : CoeffEqBelowPow p N f f := fun _ _ => rfl
lemma CoeffEqBelowPow.symm {N : ℕ} {f g : MvPowerSeries (Fin n) R} (h : CoeffEqBelowPow p N f g) : CoeffEqBelowPow p N g f :=
  fun I hI => (h I hI).symm
lemma CoeffEqBelowPow.trans {N : ℕ} {f g k : MvPowerSeries (Fin n) R} (h : CoeffEqBelowPow p N f g) (h' : CoeffEqBelowPow p N g k) :
    CoeffEqBelowPow p N f k := fun I hI => (h I hI).trans (h' I hI)
lemma CoeffEqBelowPow.mono {N M : ℕ} (hp : 0 < p) (hMN : M ≤ N) {f g : MvPowerSeries (Fin n) R} (h : CoeffEqBelowPow p N f g) :
    CoeffEqBelowPow p M f g := fun I hI => h I fun s => lt_of_lt_of_le (hI s) (Nat.pow_le_pow_right hp hMN)
lemma CoeffEqBelowPow.add {N : ℕ} {f g f' g' : MvPowerSeries (Fin n) R} (h : CoeffEqBelowPow p N f g) (h' : CoeffEqBelowPow p N f' g') :
    CoeffEqBelowPow p N (f + f') (g + g') := fun I hI => by simp only [map_add, h I hI, h' I hI]
lemma CoeffEqBelowPow.sum {N : ℕ} {ι : Type*} (s : Finset ι) {f g : ι → MvPowerSeries (Fin n) R}
    (h : ∀ i ∈ s, CoeffEqBelowPow p N (f i) (g i)) : CoeffEqBelowPow p N (∑ i ∈ s, f i) (∑ i ∈ s, g i) := fun I hI => by
  simp only [map_sum]; exact Finset.sum_congr rfl fun i hi => h i hi I hI
lemma CoeffEqBelowPow.mul {N : ℕ} {f g f' g' : MvPowerSeries (Fin n) R} (h : CoeffEqBelowPow p N f g) (h' : CoeffEqBelowPow p N f' g') :
    CoeffEqBelowPow p N (f * f') (g * g') := fun I hI => by
  classical
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have h1 : ∀ s, x.1 s < p ^ N := fun s => lt_of_le_of_lt (by rw [← hx]; simp) (hI s)
  have h2 : ∀ s, x.2 s < p ^ N := fun s => lt_of_le_of_lt (by rw [← hx]; simp) (hI s)
  rw [h x.1 h1, h' x.2 h2]
lemma CoeffEqBelowPow.prod {N : ℕ} {ι : Type*} (s : Finset ι) {f g : ι → MvPowerSeries (Fin n) R}
    (h : ∀ i ∈ s, CoeffEqBelowPow p N (f i) (g i)) : CoeffEqBelowPow p N (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CoeffEqBelowPow.refl N 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
lemma CoeffEqBelowPow.pow {N : ℕ} {f g : MvPowerSeries (Fin n) R} (h : CoeffEqBelowPow p N f g) (k : ℕ) :
    CoeffEqBelowPow p N (f ^ k) (g ^ k) := by
  simpa using CoeffEqBelowPow.prod (Finset.range k) (f := fun _ => f) (g := fun _ => g) (fun _ _ => h)

lemma coeffEqBelowPow_zero_iff {f g : MvPowerSeries (Fin n) R} :
    CoeffEqBelowPow p 0 f g ↔ constantCoeff f = constantCoeff g := by
  constructor
  · intro h
    have := h 0 (fun s => by simp)
    simpa using this
  · intro h I hI
    have : I = 0 := by ext s; have := hI s; simp at this; simp [this]
    subst this; simpa using h

lemma eq_of_coeffEqBelowPow (hp : 1 < p) {f g : MvPowerSeries (Fin n) R} (h : ∀ N, CoeffEqBelowPow p N f g) : f = g := by
  ext I
  refine h (∑ s, I s) I fun s => lt_of_le_of_lt ?_ (Nat.lt_pow_self hp)
  exact Finset.single_le_sum (f := fun s => I s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)

end

section
variable {n : ℕ} {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]

instance instCharPMvPowerSeries : CharP (MvPowerSeries (Fin n) R) p :=
  charP_of_injective_ringHom (f := (C : R →+* MvPowerSeries (Fin n) R))
    (fun a b h => by simpa using congrArg (coeff 0) h) p

lemma coeff_mul_eq_zero_of_le {r s : MvPowerSeries (Fin n) R} {I : Fin n →₀ ℕ}
    (hr : ∀ J ≤ I, coeff J r = 0) : coeff I (r * s) = 0 := by
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [hr x.1 (by rw [← hx]; exact le_self_add), zero_mul]

lemma coeffEqBelowPow_succ_pow_zero {N : ℕ} {h : MvPowerSeries (Fin n) R} (hh : CoeffEqBelowPow p N h 0) :
    CoeffEqBelowPow p (N + 1) (h ^ p) 0 := by
  classical
  intro I hI
  have hp := (Fact.out : p.Prime)
  set P : MvPowerSeries (Fin n) R := ∑ J ∈ Finset.Iic I, monomial J (coeff J h) with hP
  have hr : ∀ J ≤ I, coeff J (h - P) = 0 := by
    intro J hJ
    rw [map_sub, hP, map_sum, Finset.sum_eq_single J]
    · simp
    · intro K _ hK; rw [coeff_monomial, if_neg (Ne.symm hK)]
    · intro hJ'; exact absurd (Finset.mem_Iic.mpr hJ) hJ'
  have hsplit : h ^ p = P ^ p + (h - P) ^ p := by
    rw [← add_pow_char]; ring
  rw [hsplit, map_add]
  have h2 : coeff I ((h - P) ^ p) = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, p = k + 1 := ⟨p - 1, by have := hp.pos; omega⟩
    rw [hk, pow_succ, mul_comm]; exact coeff_mul_eq_zero_of_le hr
  rw [h2, hP, sum_pow_char, map_sum]
  simp only [monomial_pow, coeff_monomial, map_zero, add_zero]
  refine Finset.sum_eq_zero fun J _ => ?_
  split_ifs with hJ
  · have hJ0 : coeff J h = 0 := by
      refine (hh J fun s => ?_).trans (by simp)
      have := hI s
      rw [hJ] at this
      simp only [Finsupp.smul_apply, smul_eq_mul] at this
      rw [pow_succ, mul_comm] at this
      exact Nat.lt_of_mul_lt_mul_right this
    rw [hJ0, zero_pow hp.ne_zero]
  · rfl

lemma CoeffEqBelowPow.frobenius {N : ℕ} {f g : MvPowerSeries (Fin n) R} (h : CoeffEqBelowPow p N f g) :
    CoeffEqBelowPow p (N + 1) (f ^ p) (g ^ p) := by
  have h0 : CoeffEqBelowPow p N (f - g) 0 := fun I hI => by rw [map_sub, h I hI]; simp
  have := coeffEqBelowPow_succ_pow_zero h0
  intro I hI
  have := this I hI
  rw [sub_pow_char, map_sub, map_zero, sub_eq_zero] at this
  exact this

end

section
variable {n p : ℕ} [Fact p.Prime] {K : Type u} [Field K] {R : Type*} [CommRing R] [CharP R p]

theorem ringHom_mvPowerSeries_ext (z : Fin n → K)
    (hz : ∀ x : K, ∃ a : (Fin n → Fin p) → K, x = ∑ I, (∏ m, z m ^ (I m : ℕ)) * a I ^ p)
    (T T' : K →+* MvPowerSeries (Fin n) R) (h0 : ∀ x, constantCoeff (T x) = constantCoeff (T' x))
    (h1 : ∀ s, T (z s) = T' (z s)) : T = T' := by
  have key : ∀ N x, CoeffEqBelowPow p N (T x) (T' x) := by
    intro N
    induction N with
    | zero => intro x; exact coeffEqBelowPow_zero_iff.mpr (h0 x)
    | succ N ih =>
      intro x
      obtain ⟨a, rfl⟩ := hz x
      simp only [map_sum, map_mul, map_prod, map_pow, h1]
      exact CoeffEqBelowPow.sum _ fun I _ => (CoeffEqBelowPow.refl _ _).mul (ih (a I)).frobenius
  ext x : 1
  exact eq_of_coeffEqBelowPow (Fact.out : p.Prime).one_lt fun N => key N x

end

section
variable {n p : ℕ} [hp : Fact p.Prime] {E : Type u} [NormedField E] [CharP E p] {z : Fin n → E}

noncomputable def basisMonomial (z : Fin n → E) (I : Fin n → Fin p) : E := ∏ m, z m ^ (I m : ℕ)

noncomputable def shiftedMonomialSeries (z : Fin n → E) (I : Fin n → Fin p) : MvPowerSeries (Fin n) E :=
  ∏ m, (C (z m) + X m) ^ (I m : ℕ)

lemma prod_pow_mul_prod_pow {M : Type*} [CommMonoid M] (w : Fin n → M) (I J : Fin n → Fin p) :
    (∏ m, w m ^ (I m : ℕ)) * (∏ m, w m ^ (J m : ℕ)) =
      (∏ m, w m ^ (((I m : ℕ) + J m) % p)) * (∏ m, w m ^ (((I m : ℕ) + J m) / p)) ^ p := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [← pow_add, ← pow_mul, ← pow_add]
  congr 1
  have := Nat.mod_add_div ((I m : ℕ) + J m) p
  linarith [mul_comm p (((I m : ℕ) + J m) / p)]

def addMod (I J : Fin n → Fin p) : Fin n → Fin p :=
  fun m => ⟨((I m : ℕ) + J m) % p, Nat.mod_lt _ hp.out.pos⟩

lemma eq_zero_of_sum_basisMonomial_mul_pow_eq_zero (hu : IsOrthonormalPBasis p z) (a : (Fin n → Fin p) → E) (h0 : ∑ I, basisMonomial z I * a I ^ p = 0) :
    a = 0 := by
  funext J
  have h := (hu.2 a J).1
  simp only [basisMonomial] at h0
  rw [h0, norm_zero] at h
  have : ‖a J‖ ^ p = 0 := le_antisymm h (by positivity)
  exact norm_eq_zero.mp (pow_eq_zero_iff hp.out.ne_zero |>.mp this)

noncomputable def pthPowerExpansion (hu : IsOrthonormalPBasis p z) (x : E) : (Fin n → Fin p) → E := Classical.choose (hu.1 x)

lemma eq_sum_pthPowerExpansion (hu : IsOrthonormalPBasis p z) (x : E) : x = ∑ I, basisMonomial z I * pthPowerExpansion hu x I ^ p :=
  Classical.choose_spec (hu.1 x)

lemma pthPowerExpansion_eq_of_eq_sum (hu : IsOrthonormalPBasis p z) {x : E} (a : (Fin n → Fin p) → E)
    (h : x = ∑ I, basisMonomial z I * a I ^ p) : pthPowerExpansion hu x = a := by
  have := eq_zero_of_sum_basisMonomial_mul_pow_eq_zero hu (pthPowerExpansion hu x - a) (by
    simp only [Pi.sub_apply, sub_pow_char, mul_sub, Finset.sum_sub_distrib, ← eq_sum_pthPowerExpansion hu x, ← h,
      sub_self])
  exact sub_eq_zero.mp this

lemma norm_pthPowerExpansion_pow_le (hu : IsOrthonormalPBasis p z) (x : E) (I : Fin n → Fin p) : ‖pthPowerExpansion hu x I‖ ^ p ≤ ‖x‖ := by
  have := (hu.2 (pthPowerExpansion hu x) I).1
  have h := eq_sum_pthPowerExpansion hu x
  simp only [basisMonomial] at h
  rwa [← h] at this

lemma pthPowerExpansion_add (hu : IsOrthonormalPBasis p z) (x y : E) : pthPowerExpansion hu (x + y) = pthPowerExpansion hu x + pthPowerExpansion hu y := by
  refine pthPowerExpansion_eq_of_eq_sum hu _ ?_
  simp only [Pi.add_apply, add_pow_char, mul_add, Finset.sum_add_distrib, ← eq_sum_pthPowerExpansion hu]

lemma sum_single_basisMonomial (K : Fin n → Fin p) (c : E) :
    ∑ I, basisMonomial z I * (Pi.single K c : (Fin n → Fin p) → E) I ^ p = basisMonomial z K * c ^ p := by
  rw [Finset.sum_eq_single K]
  · simp
  · intro I _ hI; simp [hI, zero_pow hp.out.ne_zero]
  · intro h; exact absurd (Finset.mem_univ K) h

lemma pthPowerExpansion_basisMonomial_mul_pow (hu : IsOrthonormalPBasis p z) (K : Fin n → Fin p) (c : E) :
    pthPowerExpansion hu (basisMonomial z K * c ^ p) = Pi.single K c :=
  pthPowerExpansion_eq_of_eq_sum hu _ (sum_single_basisMonomial K c).symm

noncomputable def truncatedTaylorMap (hu : IsOrthonormalPBasis p z) : ℕ → E → MvPowerSeries (Fin n) E
  | 0, x => C x
  | N + 1, x => ∑ I, shiftedMonomialSeries z I * truncatedTaylorMap hu N (pthPowerExpansion hu x I) ^ p

lemma truncatedTaylorMap_zero_eq_C (hu : IsOrthonormalPBasis p z) (x : E) : truncatedTaylorMap hu 0 x = C x := rfl
lemma truncatedTaylorMap_succ (hu : IsOrthonormalPBasis p z) (N : ℕ) (x : E) :
    truncatedTaylorMap hu (N + 1) x = ∑ I, shiftedMonomialSeries z I * truncatedTaylorMap hu N (pthPowerExpansion hu x I) ^ p := rfl

lemma truncatedTaylorMap_add (hu : IsOrthonormalPBasis p z) (N : ℕ) (x y : E) :
    truncatedTaylorMap hu N (x + y) = truncatedTaylorMap hu N x + truncatedTaylorMap hu N y := by
  induction N generalizing x y with
  | zero => simp [truncatedTaylorMap_zero_eq_C]
  | succ N ih =>
    simp only [truncatedTaylorMap_succ, pthPowerExpansion_add, Pi.add_apply, ih, add_pow_char, mul_add, Finset.sum_add_distrib]

lemma truncatedTaylorMap_apply_zero (hu : IsOrthonormalPBasis p z) (N : ℕ) : truncatedTaylorMap hu N 0 = 0 := by
  have := truncatedTaylorMap_add hu N 0 0
  simp only [add_zero] at this
  exact left_eq_add.mp this

lemma truncatedTaylorMap_sum (hu : IsOrthonormalPBasis p z) (N : ℕ) {ι : Type*} (s : Finset ι) (x : ι → E) :
    truncatedTaylorMap hu N (∑ i ∈ s, x i) = ∑ i ∈ s, truncatedTaylorMap hu N (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [truncatedTaylorMap_apply_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, truncatedTaylorMap_add, ih]

lemma truncatedTaylorMap_succ_basisMonomial_mul_pow (hu : IsOrthonormalPBasis p z) (N : ℕ) (K : Fin n → Fin p) (c : E) :
    truncatedTaylorMap hu (N + 1) (basisMonomial z K * c ^ p) = shiftedMonomialSeries z K * truncatedTaylorMap hu N c ^ p := by
  rw [truncatedTaylorMap_succ, pthPowerExpansion_basisMonomial_mul_pow, Finset.sum_eq_single K]
  · simp
  · intro I _ hI; simp [hI, truncatedTaylorMap_apply_zero, zero_pow hp.out.ne_zero]
  · intro h; exact absurd (Finset.mem_univ K) h

lemma constantCoeff_truncatedTaylorMap (hu : IsOrthonormalPBasis p z) (N : ℕ) (x : E) : constantCoeff (truncatedTaylorMap hu N x) = x := by
  induction N generalizing x with
  | zero => simp [truncatedTaylorMap_zero_eq_C]
  | succ N ih =>
    rw [truncatedTaylorMap_succ]
    simp only [map_sum, map_mul, map_pow, ih, shiftedMonomialSeries, map_prod, map_add, constantCoeff_C,
      constantCoeff_X, add_zero]
    exact (eq_sum_pthPowerExpansion hu x).symm

end

end Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap
