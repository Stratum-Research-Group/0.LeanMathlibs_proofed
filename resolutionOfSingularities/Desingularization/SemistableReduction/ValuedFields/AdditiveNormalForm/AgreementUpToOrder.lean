import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ValuedCharts
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AgreementUpToOrder
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves (IsOrthogonalBasis)

section
variable {n : ℕ} {R : Type u} [CommRing R]

def AgreesUpTo (p N : ℕ) (f g : MvPowerSeries (Fin n) R) : Prop :=
  ∀ I : Fin n →₀ ℕ, (∀ s, I s < p ^ N) → coeff I f = coeff I g

variable {p : ℕ}

lemma AgreesUpTo.refl (N : ℕ) (f : MvPowerSeries (Fin n) R) : AgreesUpTo p N f f := fun _ _ => rfl

lemma AgreesUpTo.symm {N : ℕ} {f g : MvPowerSeries (Fin n) R} (h : AgreesUpTo p N f g) : AgreesUpTo p N g f :=
  fun I hI => (h I hI).symm

lemma AgreesUpTo.trans {N : ℕ} {f g k : MvPowerSeries (Fin n) R} (h : AgreesUpTo p N f g) (h' : AgreesUpTo p N g k) :
    AgreesUpTo p N f k := fun I hI => (h I hI).trans (h' I hI)

lemma AgreesUpTo.mono {N M : ℕ} (hp : 0 < p) (hMN : M ≤ N) {f g : MvPowerSeries (Fin n) R} (h : AgreesUpTo p N f g) :
    AgreesUpTo p M f g := fun I hI => h I fun s => lt_of_lt_of_le (hI s) (Nat.pow_le_pow_right hp hMN)

lemma AgreesUpTo.add {N : ℕ} {f g f' g' : MvPowerSeries (Fin n) R} (h : AgreesUpTo p N f g) (h' : AgreesUpTo p N f' g') :
    AgreesUpTo p N (f + f') (g + g') := fun I hI => by simp only [map_add, h I hI, h' I hI]

lemma AgreesUpTo.sum {N : ℕ} {ι : Type*} (s : Finset ι) {f g : ι → MvPowerSeries (Fin n) R}
    (h : ∀ i ∈ s, AgreesUpTo p N (f i) (g i)) : AgreesUpTo p N (∑ i ∈ s, f i) (∑ i ∈ s, g i) := fun I hI => by
  simp only [map_sum]; exact Finset.sum_congr rfl fun i hi => h i hi I hI

lemma AgreesUpTo.mul {N : ℕ} {f g f' g' : MvPowerSeries (Fin n) R} (h : AgreesUpTo p N f g) (h' : AgreesUpTo p N f' g') :
    AgreesUpTo p N (f * f') (g * g') := fun I hI => by
  classical
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have h1 : ∀ s, x.1 s < p ^ N := fun s => lt_of_le_of_lt (by rw [← hx]; simp) (hI s)
  have h2 : ∀ s, x.2 s < p ^ N := fun s => lt_of_le_of_lt (by rw [← hx]; simp) (hI s)
  rw [h x.1 h1, h' x.2 h2]

lemma AgreesUpTo.prod {N : ℕ} {ι : Type*} (s : Finset ι) {f g : ι → MvPowerSeries (Fin n) R}
    (h : ∀ i ∈ s, AgreesUpTo p N (f i) (g i)) : AgreesUpTo p N (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AgreesUpTo.refl N 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma AgreesUpTo.pow {N : ℕ} {f g : MvPowerSeries (Fin n) R} (h : AgreesUpTo p N f g) (k : ℕ) :
    AgreesUpTo p N (f ^ k) (g ^ k) := by
  simpa using AgreesUpTo.prod (Finset.range k) (f := fun _ => f) (g := fun _ => g) (fun _ _ => h)

lemma agrees_zero_iff {f g : MvPowerSeries (Fin n) R} :
    AgreesUpTo p 0 f g ↔ constantCoeff f = constantCoeff g := by
  constructor
  · intro h
    have := h 0 (fun s => by simp)
    simpa using this
  · intro h I hI
    have : I = 0 := by ext s; have := hI s; simp at this; simp [this]
    subst this; simpa using h

lemma eq_of_agrees (hp : 1 < p) {f g : MvPowerSeries (Fin n) R} (h : ∀ N, AgreesUpTo p N f g) : f = g := by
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

lemma agrees_pow_zero {N : ℕ} {h : MvPowerSeries (Fin n) R} (hh : AgreesUpTo p N h 0) :
    AgreesUpTo p (N + 1) (h ^ p) 0 := by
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

lemma AgreesUpTo.frobenius {N : ℕ} {f g : MvPowerSeries (Fin n) R} (h : AgreesUpTo p N f g) :
    AgreesUpTo p (N + 1) (f ^ p) (g ^ p) := by
  have h0 : AgreesUpTo p N (f - g) 0 := fun I hI => by rw [map_sub, h I hI]; simp
  have := agrees_pow_zero h0
  intro I hI
  have := this I hI
  rw [sub_pow_char, map_sub, map_zero, sub_eq_zero] at this
  exact this

end

section
variable {n p : ℕ} [Fact p.Prime] {K : Type u} [Field K] {R : Type*} [CommRing R] [CharP R p]

theorem unique (z : Fin n → K)
    (hz : ∀ x : K, ∃ a : (Fin n → Fin p) → K, x = ∑ I, (∏ m, z m ^ (I m : ℕ)) * a I ^ p)
    (T T' : K →+* MvPowerSeries (Fin n) R) (h0 : ∀ x, constantCoeff (T x) = constantCoeff (T' x))
    (h1 : ∀ s, T (z s) = T' (z s)) : T = T' := by
  have key : ∀ N x, AgreesUpTo p N (T x) (T' x) := by
    intro N
    induction N with
    | zero => intro x; exact agrees_zero_iff.mpr (h0 x)
    | succ N ih =>
      intro x
      obtain ⟨a, rfl⟩ := hz x
      simp only [map_sum, map_mul, map_prod, map_pow, h1]
      exact AgreesUpTo.sum _ fun I _ => (AgreesUpTo.refl _ _).mul (ih (a I)).frobenius
  ext x : 1
  exact eq_of_agrees (Fact.out : p.Prime).one_lt fun N => key N x

end

section
variable {n p : ℕ} [hp : Fact p.Prime] {E : Type u} [NormedField E] [CharP E p] {z : Fin n → E}

noncomputable def monomialOf (z : Fin n → E) (I : Fin n → Fin p) : E := ∏ m, z m ^ (I m : ℕ)

noncomputable def monomialSet (z : Fin n → E) (I : Fin n → Fin p) : MvPowerSeries (Fin n) E :=
  ∏ m, (C (z m) + X m) ^ (I m : ℕ)

lemma prod_split {M : Type*} [CommMonoid M] (w : Fin n → M) (I J : Fin n → Fin p) :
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

lemma independent_of_prime (hu : IsOrthogonalBasis p z) (a : (Fin n → Fin p) → E) (h0 : ∑ I, monomialOf z I * a I ^ p = 0) :
    a = 0 := by
  funext J
  have h := (hu.2 a J).1
  simp only [monomialOf] at h0
  rw [h0, norm_zero] at h
  have : ‖a J‖ ^ p = 0 := le_antisymm h (by positivity)
  exact norm_eq_zero.mp (pow_eq_zero_iff hp.out.ne_zero |>.mp this)

noncomputable def exponent (hu : IsOrthogonalBasis p z) (x : E) : (Fin n → Fin p) → E := Classical.choose (hu.1 x)

lemma expansion_spec (hu : IsOrthogonalBasis p z) (x : E) : x = ∑ I, monomialOf z I * exponent hu x I ^ p :=
  Classical.choose_spec (hu.1 x)

lemma expansion_unique (hu : IsOrthogonalBasis p z) {x : E} (a : (Fin n → Fin p) → E)
    (h : x = ∑ I, monomialOf z I * a I ^ p) : exponent hu x = a := by
  have := independent_of_prime hu (exponent hu x - a) (by
    simp only [Pi.sub_apply, sub_pow_char, mul_sub, Finset.sum_sub_distrib, ← expansion_spec hu x, ← h,
      sub_self])
  exact sub_eq_zero.mp this

lemma expansion_normalize (hu : IsOrthogonalBasis p z) (x : E) (I : Fin n → Fin p) : ‖exponent hu x I‖ ^ p ≤ ‖x‖ := by
  have := (hu.2 (exponent hu x) I).1
  have h := expansion_spec hu x
  simp only [monomialOf] at h
  rwa [← h] at this

lemma expansion_add (hu : IsOrthogonalBasis p z) (x y : E) : exponent hu (x + y) = exponent hu x + exponent hu y := by
  refine expansion_unique hu _ ?_
  simp only [Pi.add_apply, add_pow_char, mul_add, Finset.sum_add_distrib, ← expansion_spec hu]

lemma sum_single_mono (K : Fin n → Fin p) (c : E) :
    ∑ I, monomialOf z I * (Pi.single K c : (Fin n → Fin p) → E) I ^ p = monomialOf z K * c ^ p := by
  rw [Finset.sum_eq_single K]
  · simp
  · intro I _ hI; simp [hI, zero_pow hp.out.ne_zero]
  · intro h; exact absurd (Finset.mem_univ K) h

lemma expansion_single (hu : IsOrthogonalBasis p z) (K : Fin n → Fin p) (c : E) :
    exponent hu (monomialOf z K * c ^ p) = Pi.single K c :=
  expansion_unique hu _ (sum_single_mono K c).symm

noncomputable def truncatedSeries (hu : IsOrthogonalBasis p z) : ℕ → E → MvPowerSeries (Fin n) E
  | 0, x => C x
  | N + 1, x => ∑ I, monomialSet z I * truncatedSeries hu N (exponent hu x I) ^ p

lemma apply_zero (hu : IsOrthogonalBasis p z) (x : E) : truncatedSeries hu 0 x = C x := rfl

lemma apply_succ (hu : IsOrthogonalBasis p z) (N : ℕ) (x : E) :
    truncatedSeries hu (N + 1) x = ∑ I, monomialSet z I * truncatedSeries hu N (exponent hu x I) ^ p := rfl

lemma apply_add (hu : IsOrthogonalBasis p z) (N : ℕ) (x y : E) :
    truncatedSeries hu N (x + y) = truncatedSeries hu N x + truncatedSeries hu N y := by
  induction N generalizing x y with
  | zero => simp [apply_zero]
  | succ N ih =>
    simp only [apply_succ, expansion_add, Pi.add_apply, ih, add_pow_char, mul_add, Finset.sum_add_distrib]

lemma zero_apply (hu : IsOrthogonalBasis p z) (N : ℕ) : truncatedSeries hu N 0 = 0 := by
  have := apply_add hu N 0 0
  simp only [add_zero] at this
  exact left_eq_add.mp this

lemma apply_sum (hu : IsOrthogonalBasis p z) (N : ℕ) {ι : Type*} (s : Finset ι) (x : ι → E) :
    truncatedSeries hu N (∑ i ∈ s, x i) = ∑ i ∈ s, truncatedSeries hu N (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_apply]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, apply_add, ih]

lemma tau_single (hu : IsOrthogonalBasis p z) (N : ℕ) (K : Fin n → Fin p) (c : E) :
    truncatedSeries hu (N + 1) (monomialOf z K * c ^ p) = monomialSet z K * truncatedSeries hu N c ^ p := by
  rw [apply_succ, expansion_single, Finset.sum_eq_single K]
  · simp
  · intro I _ hI; simp [hI, zero_apply, zero_pow hp.out.ne_zero]
  · intro h; exact absurd (Finset.mem_univ K) h

lemma constantCoeff_tau (hu : IsOrthogonalBasis p z) (N : ℕ) (x : E) : constantCoeff (truncatedSeries hu N x) = x := by
  induction N generalizing x with
  | zero => simp [apply_zero]
  | succ N ih =>
    rw [apply_succ]
    simp only [map_sum, map_mul, map_pow, ih, monomialSet, map_prod, map_add, constantCoeff_C,
      constantCoeff_X, add_zero]
    exact (expansion_spec hu x).symm

end

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AgreementUpToOrder
