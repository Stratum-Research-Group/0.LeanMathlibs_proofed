import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.Fibrations
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.DegreeShiftTwist
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberBaseChange

section
variable {τ : Type} {K : Type u} [CommRing K]

def order (d : ℕ) (f : MvPowerSeries τ K) : Prop := ∀ J : τ →₀ ℕ, J.degree < d → coeff J f = 0

lemma order_zero (f : MvPowerSeries τ K) : order 0 f := fun _ h => absurd h (Nat.not_lt_zero _)

lemma order.mono {d e : ℕ} {f : MvPowerSeries τ K} (h : order d f) (he : e ≤ d) : order e f :=
  fun J hJ => h J (lt_of_lt_of_le hJ he)

lemma order_of_eq_zero (d : ℕ) : order d (0 : MvPowerSeries τ K) := fun J _ => by simp

lemma order.add {d : ℕ} {f g : MvPowerSeries τ K} (hf : order d f) (hg : order d g) : order d (f + g) :=
  fun J hJ => by rw [map_add, hf J hJ, hg J hJ, add_zero]

lemma order.neg {d : ℕ} {f : MvPowerSeries τ K} (hf : order d f) : order d (-f) :=
  fun J hJ => by rw [map_neg, hf J hJ, neg_zero]

lemma order.sub {d : ℕ} {f g : MvPowerSeries τ K} (hf : order d f) (hg : order d g) : order d (f - g) :=
  fun J hJ => by rw [map_sub, hf J hJ, hg J hJ, sub_zero]

lemma order.smul {d : ℕ} {f : MvPowerSeries τ K} (a : K) (hf : order d f) : order d (a • f) :=
  fun J hJ => by simp [hf J hJ]

lemma order_sum {ι : Type*} (s : Finset ι) {d : ℕ} (f : ι → MvPowerSeries τ K)
    (h : ∀ i ∈ s, order d (f i)) : order d (∑ i ∈ s, f i) := fun J hJ => by
  rw [map_sum]; exact Finset.sum_eq_zero fun i hi => h i hi J hJ

lemma order.mul {d e : ℕ} {f g : MvPowerSeries τ K} (hf : order d f) (hg : order e g) :
    order (d + e) (f * g) := by
  classical
  intro J hJ
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' : x.1 + x.2 = J := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have : x.1.degree + x.2.degree = J.degree := by rw [← map_add, hx']
  by_cases h1 : x.1.degree < d
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

lemma order_eq_one_iff {f : MvPowerSeries τ K} : order 1 f ↔ constantCoeff f = 0 := by
  constructor
  · intro h; rw [← coeff_zero_eq_constantCoeff_apply]; exact h 0 (by simp)
  · intro h J hJ
    have : J = 0 := (Finsupp.degree_eq_zero_iff J).1 (by omega)
    subst this; rw [coeff_zero_eq_constantCoeff_apply, h]

lemma order_X (i : τ) : order 1 (X i : MvPowerSeries τ K) := order_eq_one_iff.2 (by simp)

lemma order_multiset_prod {ι : Type*} (a : ι → MvPowerSeries τ K) (ha : ∀ i, order 1 (a i))
    (s : Multiset ι) : order (Multiset.card s) (s.map a).prod := by
  induction s using Multiset.induction_on with
  | empty => exact order_zero _
  | cons i s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, add_comm]
    exact (ha i).mul ih

lemma order_multiset_prod_sub {ι : Type*} (a b : ι → MvPowerSeries τ K) (ha : ∀ i, order 1 (a i))
    (hb : ∀ i, order 1 (b i)) {k : ℕ} (hab : ∀ i, order k (a i - b i)) (s : Multiset ι) :
    order (k + Multiset.card s - 1) ((s.map a).prod - (s.map b).prod) := by
  induction s using Multiset.induction_on with
  | empty => simp only [Multiset.map_zero, Multiset.prod_zero, sub_self]; exact order_of_eq_zero _
  | cons i s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.card_cons]
    have e : a i * (s.map a).prod - b i * (s.map b).prod =
        a i * ((s.map a).prod - (s.map b).prod) + (a i - b i) * (s.map b).prod := by ring
    rw [e]
    refine order.add ?_ (((hab i).mul (order_multiset_prod b hb s)).mono (by omega))
    rcases Nat.eq_zero_or_pos (Multiset.card s) with h0 | h0
    · rw [Multiset.card_eq_zero.1 h0]
      simp only [Multiset.map_zero, Multiset.prod_zero, sub_self, mul_zero]
      exact order_of_eq_zero _
    · exact ((ha i).mul ih).mono (by omega)

lemma prod_eq_multiset_prod {σ R : Type*} [CommMonoid R] (a : σ → R) (I : σ →₀ ℕ) :
    (I.prod fun c e => a c ^ e) = (Finsupp.toMultiset I |>.map a).prod := by
  classical
  induction I using Finsupp.induction with
  | zero => simp
  | single_add c n I hc hn ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), ih,
      map_add, Multiset.map_add, Multiset.prod_add,
      Finsupp.toMultiset_single, Multiset.map_nsmul, Multiset.prod_nsmul, Multiset.map_singleton,
      Multiset.prod_singleton]
    simp [Finsupp.prod_single_index]

lemma card_toMultiset_eq {σ : Type*} (I : σ →₀ ℕ) :
    Multiset.card (Finsupp.toMultiset I) = I.degree := by
  rw [Finsupp.card_toMultiset, Finsupp.degree_apply]; rfl

end

section
variable {σ τ : Type} [Finite σ] {K : Type u} [CommRing K]

lemma hasSubst_of_order_pos {a : σ → MvPowerSeries τ K} (ha : ∀ i, order 1 (a i)) : HasSubst a :=
  hasSubst_of_constantCoeff_zero fun i => order_eq_one_iff.1 (ha i)

lemma order_subst_sub {a b : σ → MvPowerSeries τ K} (ha : ∀ i, order 1 (a i))
    (hb : ∀ i, order 1 (b i)) {k m : ℕ} (hm : 1 ≤ m) (hab : ∀ i, order k (a i - b i))
    (f : MvPowerSeries σ K) (hf : ∀ J : σ →₀ ℕ, J ≠ 0 → J.degree < m → coeff J f = 0) :
    order (k + m - 1) (subst a f - subst b f) := by
  intro J hJ
  rw [map_sub, coeff_subst (hasSubst_of_order_pos ha), coeff_subst (hasSubst_of_order_pos hb), sub_eq_zero]
  refine finsum_congr fun I => ?_
  by_cases hI0 : I = 0
  · subst hI0; simp
  by_cases hI : I.degree < m
  · rw [hf I hI0 hI, zero_smul, zero_smul]
  · congr 1
    rw [prod_eq_multiset_prod, prod_eq_multiset_prod, ← sub_eq_zero, ← map_sub]
    refine order_multiset_prod_sub a b ha hb hab _ J ?_
    rw [card_toMultiset_eq]; omega

lemma order_subst {a : σ → MvPowerSeries τ K} (ha : ∀ i, order 1 (a i)) {d : ℕ}
    (f : MvPowerSeries σ K) (hf : order d f) : order d (subst a f) := by
  intro J hJ
  rw [coeff_subst (hasSubst_of_order_pos ha)]
  refine finsum_eq_zero_of_forall_eq_zero fun I => ?_
  by_cases hI : I.degree < d
  · rw [hf I hI, zero_smul]
  · rw [prod_eq_multiset_prod, order_multiset_prod a ha _ J (by rw [card_toMultiset_eq]; omega),
      smul_zero]

end

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {R : Type u} [CommRing R]

lemma eq_single_of_degree_eq_one (J : σ →₀ ℕ) (h : J.degree = 1) :
    ∃ l, J = Finsupp.single l 1 := by
  rw [Finsupp.degree_eq_sum] at h
  obtain ⟨i, hi⟩ : ∃ i, J i ≠ 0 := by
    by_contra hc; push Not at hc; simp [hc] at h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
  have hJi : J i = 1 := by omega
  have hrest : ∀ j ∈ Finset.univ.erase i, J j = 0 := Finset.sum_eq_zero_iff.1 (by omega)
  refine ⟨i, Finsupp.ext fun j => ?_⟩
  by_cases hj : j = i
  · subst hj; simp [hJi]
  · rw [Finsupp.single_apply, if_neg (Ne.symm hj)]
    exact hrest j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩)

variable (E : σ → MvPowerSeries σ R) (A B : Matrix σ σ R)

noncomputable def nonlinearPart (m : σ) : MvPowerSeries σ R := E m - ∑ l, A m l • X l

noncomputable def chartMap (G : σ → MvPowerSeries σ R) : σ → MvPowerSeries σ R :=
  fun m => ∑ l, B m l • (X l - subst G (nonlinearPart E A l))

noncomputable def square : ℕ → σ → MvPowerSeries σ R
  | 0 => 0
  | k + 1 => chartMap E A B (square k)

noncomputable def inverse (m : σ) : MvPowerSeries σ R := fun K => square E A B (K.degree + 1) m K

lemma coeff_eq_apply (f : MvPowerSeries σ R) (K : σ →₀ ℕ) : coeff K f = f K := rfl

lemma substInverse_apply (m : σ) (K : σ →₀ ℕ) : inverse E A B m K = square E A B (K.degree + 1) m K := rfl

lemma coeff_inv (m : σ) (K : σ →₀ ℕ) :
    coeff K (inverse E A B m) = coeff K (square E A B (K.degree + 1) m) := by
  rw [coeff_eq_apply, coeff_eq_apply, substInverse_apply]

variable {E A B}
variable (hE0 : ∀ m, constantCoeff (E m) = 0)
  (hE1 : ∀ m l, coeff (Finsupp.single l 1) (E m) = A m l)
include hE0 hE1

lemma coeff_nonlinearPart (m : σ) (J : σ →₀ ℕ) (hJ : J ≠ 0) (hJ2 : J.degree < 2) :
    coeff J (nonlinearPart E A m) = 0 := by
  have h1 : J.degree = 1 := by
    have : J.degree ≠ 0 := fun h => hJ ((Finsupp.degree_eq_zero_iff J).1 h)
    omega
  obtain ⟨l, rfl⟩ := eq_single_of_degree_eq_one J h1
  simp only [nonlinearPart, map_sub, map_sum, coeff_smul, coeff_X, hE1]
  rw [Finset.sum_eq_single l]
  · simp
  · intro b _ hb
    rw [if_neg]; · simp
    intro h; exact hb (Finsupp.single_left_injective one_ne_zero h).symm
  · simp

lemma constantCoeff_nonlinearPart (m : σ) : constantCoeff (nonlinearPart E A m) = 0 := by
  simp [nonlinearPart, hE0, map_sum]

lemma order_nonlinearPart (m : σ) (G : σ → MvPowerSeries σ R) (hG : ∀ i, order 1 (G i)) :
    order 2 (subst G (nonlinearPart E A m)) := by
  have := order_subst_sub (k := 1) (m := 2) hG (fun _ => order_of_eq_zero 1) (by norm_num)
    (fun i => by simpa using hG i) (nonlinearPart E A m) (coeff_nonlinearPart hE0 hE1 m)
  intro K hK
  have h0 : coeff K (subst (fun _ : σ => (0 : MvPowerSeries σ R)) (nonlinearPart E A m)) = 0 := by
    rw [coeff_subst HasSubst.zero]
    refine finsum_eq_zero_of_forall_eq_zero fun J => ?_
    by_cases hJ : J = 0
    · subst hJ; simp [coeff_zero_eq_constantCoeff_apply, constantCoeff_nonlinearPart hE0 hE1]
    · obtain ⟨i, hi⟩ : ∃ i, J i ≠ 0 := by
        by_contra hc; push Not at hc; exact hJ (Finsupp.ext hc)
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi), map_zero, smul_zero]
  have := this K (by omega)
  rwa [map_sub, h0, sub_zero] at this

lemma order_coordinateChange (G : σ → MvPowerSeries σ R) (hG : ∀ i, order 1 (G i)) (m : σ) :
    order 1 (chartMap E A B G m) := by
  refine order_sum _ _ fun l _ => order.smul _ ((order_X l).sub ?_)
  exact order_eq_one_iff.2 (constantCoeff_subst_eq_zero (hasSubst_of_order_pos hG)
    (fun i => order_eq_one_iff.1 (hG i)) (constantCoeff_nonlinearPart hE0 hE1 _))

lemma order_sq : ∀ k m, order 1 (square E A B k m)
  | 0, m => by simpa [square] using order_of_eq_zero 1
  | k + 1, m => order_coordinateChange hE0 hE1 _ (order_sq k) m

lemma coordinateChange_sub {d : ℕ} (G G' : σ → MvPowerSeries σ R) (hG : ∀ i, order 1 (G i))
    (hG' : ∀ i, order 1 (G' i)) (hd : ∀ i, order (d + 1) (G i - G' i)) (m : σ) :
    order (d + 2) (chartMap E A B G m - chartMap E A B G' m) := by
  simp only [chartMap, ← Finset.sum_sub_distrib, ← smul_sub]
  refine order_sum _ _ fun l _ => order.smul _ ?_
  have := order_subst_sub (m := 2) hG hG' (by norm_num) hd (nonlinearPart E A l) (coeff_nonlinearPart hE0 hE1 l)
  have h : X l - subst G (nonlinearPart E A l) - (X l - subst G' (nonlinearPart E A l)) =
      -(subst G (nonlinearPart E A l) - subst G' (nonlinearPart E A l)) := by ring
  rw [h]; exact (this.mono (by omega)).neg

lemma sq_eq_of_agree : ∀ k m, order (k + 1) (square E A B (k + 1) m - square E A B (k + 2) m)
  | 0, m => (order_sq hE0 hE1 1 m).sub (order_sq hE0 hE1 2 m)
  | k + 1, m => coordinateChange_sub hE0 hE1 _ _ (order_sq hE0 hE1 _) (order_sq hE0 hE1 _) (sq_eq_of_agree k) m

lemma sq_isStable (K : σ →₀ ℕ) (m : σ) :
    ∀ j, K.degree + 1 ≤ j → coeff K (square E A B j m) = coeff K (square E A B (K.degree + 1) m) := by
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hj with h | h
    · rw [h]
    · have hj1 : K.degree + 1 ≤ j := by omega
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have := sq_eq_of_agree (B := B) hE0 hE1 j' m K (by omega)
      rw [map_sub, sub_eq_zero] at this
      rw [← this, ih hj1]

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberBaseChange
