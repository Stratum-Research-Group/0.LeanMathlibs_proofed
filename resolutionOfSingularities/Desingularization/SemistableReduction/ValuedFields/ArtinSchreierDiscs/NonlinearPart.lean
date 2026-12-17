import Mathlib
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.HigherOrderTerms.NilpotentInverse
open MvPowerSeries

variable {R : Type u} [CommRing R] {σ : Type*} [Fintype σ] [DecidableEq σ]

def order (d : ℕ) (f : MvPowerSeries σ R) : Prop :=
  ∀ K : σ →₀ ℕ, K.degree < d → coeff K f = 0

lemma order.mono {d e : ℕ} {f : MvPowerSeries σ R} (h : order d f) (he : e ≤ d) : order e f :=
  fun K hK => h K (lt_of_lt_of_le hK he)

lemma order.add {d : ℕ} {f g : MvPowerSeries σ R} (hf : order d f) (hg : order d g) :
    order d (f + g) := fun K hK => by rw [map_add, hf K hK, hg K hK, add_zero]

lemma order.sub {d : ℕ} {f g : MvPowerSeries σ R} (hf : order d f) (hg : order d g) :
    order d (f - g) := fun K hK => by rw [map_sub, hf K hK, hg K hK, sub_zero]

lemma order.smul {d : ℕ} {f : MvPowerSeries σ R} (hf : order d f) (c : R) :
    order d (c • f) := fun K hK => by rw [coeff_smul, hf K hK, mul_zero]

lemma order_zero (d : ℕ) : order d (0 : MvPowerSeries σ R) := fun K _ => map_zero _

lemma order_eq_zero_of_isUnit (f : MvPowerSeries σ R) : order 0 f := fun K hK => absurd hK (Nat.not_lt_zero _)

lemma order.sum {d : ℕ} {ι : Type*} (s : Finset ι) {f : ι → MvPowerSeries σ R}
    (h : ∀ i ∈ s, order d (f i)) : order d (∑ i ∈ s, f i) := fun K hK => by
  rw [map_sum]; exact Finset.sum_eq_zero fun i hi => h i hi K hK

lemma order.mul {a b : ℕ} {f g : MvPowerSeries σ R} (hf : order a f) (hg : order b g) :
    order (a + b) (f * g) := by
  intro K hK
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have hdeg : x.1.degree + x.2.degree = K.degree := by rw [← hx, map_add]
  rcases lt_or_ge x.1.degree a with h1 | h1
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

lemma order_eq_one_of_constantCoeff {f : MvPowerSeries σ R} (h : constantCoeff f = 0) : order 1 f := by
  intro K hK
  have : K = 0 := by
    have h0 : K.degree = 0 := by omega
    exact (Finsupp.degree_eq_zero_iff K).1 h0
  subst this; simpa using h

lemma order.pow {f : MvPowerSeries σ R} (hf : order 1 f) : ∀ e : ℕ, order e (f ^ e)
  | 0 => order_eq_zero_of_isUnit _
  | e + 1 => by rw [pow_succ, add_comm]; exact (order.pow hf e).mul hf |>.mono (by omega)

lemma order_pow_sub {d : ℕ} {x y : MvPowerSeries σ R} (hd : order (d + 1) (x - y))
    (hx : order 1 x) (hy : order 1 y) : ∀ e : ℕ, order (d + e) (x ^ e - y ^ e)
  | 0 => by simpa using order_zero (R := R) (σ := σ) d
  | e + 1 => by
    have h1 := hd.mul (hx.pow e)
    have h2 := hy.mul (order_pow_sub hd hx hy e)
    have : x ^ (e + 1) - y ^ (e + 1) = (x - y) * x ^ e + y * (x ^ e - y ^ e) := by ring
    rw [this]
    exact (h1.mono (by omega)).add (h2.mono (by omega))

lemma order_prod_sub {d : ℕ} {a b : σ → MvPowerSeries σ R}
    (hd : ∀ i, order (d + 1) (a i - b i)) (ha : ∀ i, order 1 (a i)) (hb : ∀ i, order 1 (b i))
    (J : σ →₀ ℕ) (s : Finset σ) :
    order (d + ∑ i ∈ s, J i) ((∏ i ∈ s, a i ^ J i) - ∏ i ∈ s, b i ^ J i) := by
  induction s using Finset.induction_on with
  | empty => simpa using order_zero (R := R) (σ := σ) d
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have hA : order (∑ j ∈ s, J j) (∏ j ∈ s, a j ^ J j) := by
      clear ih hi
      induction s using Finset.induction_on with
      | empty => simpa using order_eq_zero_of_isUnit (R := R) (σ := σ) 1
      | insert j s hj ih' =>
        rw [Finset.prod_insert hj, Finset.sum_insert hj]; exact ((ha j).pow _).mul ih'
    have h1 := (order_pow_sub (hd i) (ha i) (hb i) (J i)).mul hA
    have h2 := ((hb i).pow (J i)).mul ih
    have : a i ^ J i * ∏ j ∈ s, a j ^ J j - b i ^ J i * ∏ j ∈ s, b j ^ J j =
        (a i ^ J i - b i ^ J i) * ∏ j ∈ s, a j ^ J j +
          b i ^ J i * ((∏ j ∈ s, a j ^ J j) - ∏ j ∈ s, b j ^ J j) := by ring
    rw [this]
    exact (h1.mono (by omega)).add (h2.mono (by omega))

lemma hasSubst_of_const {a : σ → MvPowerSeries σ R} (h : ∀ i, constantCoeff (a i) = 0) :
    HasSubst a := ⟨fun s => by rw [h s]; exact IsNilpotent.zero, fun _ => Set.toFinite _⟩

lemma prod_eq_prod_components (a : σ → MvPowerSeries σ R) (J : σ →₀ ℕ) :
    (J.prod fun s e => a s ^ e) = ∏ i, a i ^ J i :=
  Finsupp.prod_fintype _ _ (fun _ => pow_zero _)

lemma order_subst_sub {d m : ℕ} (hm : 1 ≤ m) {a b : σ → MvPowerSeries σ R}
    (ha0 : ∀ i, constantCoeff (a i) = 0) (hb0 : ∀ i, constantCoeff (b i) = 0)
    (hd : ∀ i, order (d + 1) (a i - b i)) (f : MvPowerSeries σ R)
    (hf : ∀ J : σ →₀ ℕ, J ≠ 0 → J.degree < m → coeff J f = 0) :
    order (d + m) (subst a f - subst b f) := by
  intro K hK
  rw [map_sub, coeff_subst (hasSubst_of_const ha0), coeff_subst (hasSubst_of_const hb0),
    ← finsum_sub_distrib (coeff_subst_finite (hasSubst_of_const ha0) f K)
      (coeff_subst_finite (hasSubst_of_const hb0) f K)]
  refine finsum_eq_zero_of_forall_eq_zero fun J => ?_
  rw [← smul_sub, ← map_sub, prod_eq_prod_components, prod_eq_prod_components]
  by_cases hJ0 : J = 0
  · subst hJ0; simp
  by_cases hJm : J.degree < m
  · rw [hf J hJ0 hJm, zero_smul]
  · have := order_prod_sub hd (fun i => order_eq_one_of_constantCoeff (ha0 i)) (fun i => order_eq_one_of_constantCoeff (hb0 i)) J
      Finset.univ
    rw [← Finsupp.degree_eq_sum] at this
    rw [this K (by omega), smul_zero]

lemma eq_single_of_degree_one (J : σ →₀ ℕ) (h : J.degree = 1) : ∃ l, J = Finsupp.single l 1 := by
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

section
variable (E : σ → MvPowerSeries σ R) (A B : Matrix σ σ R)

noncomputable def nilpotencyLevel (m : σ) : MvPowerSeries σ R := E m - ∑ l, A m l • X l

noncomputable def invariantMap (G : σ → MvPowerSeries σ R) : σ → MvPowerSeries σ R :=
  fun m => ∑ l, B m l • (X l - subst G (nilpotencyLevel E A l))

noncomputable def square : ℕ → σ → MvPowerSeries σ R
  | 0 => 0
  | k + 1 => invariantMap E A B (square k)

variable {E A B}
variable (hE0 : ∀ m, constantCoeff (E m) = 0)
  (hE1 : ∀ m l, coeff (Finsupp.single l 1) (E m) = A m l)
include hE0 hE1

lemma coeff_nonlinearPart (m : σ) (J : σ →₀ ℕ) (hJ : J ≠ 0) (hJ2 : J.degree < 2) :
    coeff J (nilpotencyLevel E A m) = 0 := by
  have h1 : J.degree = 1 := by
    have : J.degree ≠ 0 := fun h => hJ ((Finsupp.degree_eq_zero_iff J).1 h)
    omega
  obtain ⟨l, rfl⟩ := eq_single_of_degree_one J h1
  simp only [nilpotencyLevel, map_sub, map_sum, coeff_smul, coeff_X, hE1]
  rw [Finset.sum_eq_single l]
  · simp
  · intro b _ hb
    rw [if_neg]; · simp
    intro h; exact hb (Finsupp.single_left_injective one_ne_zero h).symm
  · simp

lemma constantCoeff_nonlinearPart (m : σ) : constantCoeff (nilpotencyLevel E A m) = 0 := by
  simp [nilpotencyLevel, hE0, map_sum]

lemma order_nonlinearPart (m : σ) (G : σ → MvPowerSeries σ R) (hG : ∀ i, constantCoeff (G i) = 0) :
    order 2 (subst G (nilpotencyLevel E A m)) := by
  have := order_subst_sub (d := 0) (m := 2) (by norm_num) hG (fun _ => map_zero _)
    (fun i => by simpa using order_eq_one_of_constantCoeff (hG i)) (nilpotencyLevel E A m) (coeff_nonlinearPart hE0 hE1 m)
  intro K hK
  have h0 : coeff K (subst (fun _ : σ => (0 : MvPowerSeries σ R)) (nilpotencyLevel E A m)) = 0 := by
    rw [coeff_subst HasSubst.zero]
    refine finsum_eq_zero_of_forall_eq_zero fun J => ?_
    by_cases hJ : J = 0
    · subst hJ; simp [coeff_zero_eq_constantCoeff_apply, constantCoeff_nonlinearPart hE0 hE1]
    · obtain ⟨i, hi⟩ : ∃ i, J i ≠ 0 := by
        by_contra hc; push Not at hc; exact hJ (Finsupp.ext hc)
      rw [prod_eq_prod_components, Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi), map_zero, smul_zero]
  have := this K (by omega)
  rwa [map_sub, h0, sub_zero] at this

lemma constantCoeff_inverseSubst (G : σ → MvPowerSeries σ R) (hG : ∀ i, constantCoeff (G i) = 0) (m : σ) :
    constantCoeff (invariantMap E A B G m) = 0 := by
  simp only [invariantMap, map_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [smul_eq_C_mul, map_mul, map_sub, constantCoeff_X,
    constantCoeff_subst_eq_zero (hasSubst_of_const hG) hG (constantCoeff_nonlinearPart hE0 hE1 _), sub_zero, mul_zero]

lemma constantCoeff_sq : ∀ k m, constantCoeff (square E A B k m) = 0
  | 0, m => by simp [square]
  | k + 1, m => constantCoeff_inverseSubst hE0 hE1 _ (constantCoeff_sq k) m

lemma inverseSubst_sub {d : ℕ} (G G' : σ → MvPowerSeries σ R) (hG : ∀ i, constantCoeff (G i) = 0)
    (hG' : ∀ i, constantCoeff (G' i) = 0) (hd : ∀ i, order (d + 1) (G i - G' i)) (m : σ) :
    order (d + 2) (invariantMap E A B G m - invariantMap E A B G' m) := by
  simp only [invariantMap, ← Finset.sum_sub_distrib, ← smul_sub]
  refine order.sum _ fun l _ => order.smul ?_ _
  have := order_subst_sub (m := 2) (by norm_num) hG hG' hd (nilpotencyLevel E A l) (coeff_nonlinearPart hE0 hE1 l)
  have h : X l - subst G (nilpotencyLevel E A l) - (X l - subst G' (nilpotencyLevel E A l)) =
      -(subst G (nilpotencyLevel E A l) - subst G' (nilpotencyLevel E A l)) := by ring
  rw [h]; intro K hK; rw [map_neg, this K hK, neg_zero]

lemma trunc_sq_eq : ∀ k m, order (k + 1) (square E A B (k + 1) m - square E A B (k + 2) m)
  | 0, m => (order_eq_one_of_constantCoeff (constantCoeff_sq hE0 hE1 1 m)).sub (order_eq_one_of_constantCoeff (constantCoeff_sq hE0 hE1 2 m))
  | k + 1, m => inverseSubst_sub hE0 hE1 _ _ (constantCoeff_sq hE0 hE1 _) (constantCoeff_sq hE0 hE1 _) (trunc_sq_eq k) m

lemma trunc_sq_stabilizes (K : σ →₀ ℕ) (m : σ) :
    ∀ j, K.degree + 1 ≤ j → coeff K (square E A B j m) = coeff K (square E A B (K.degree + 1) m) := by
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hj with h | h
    · rw [h]
    · have hj1 : K.degree + 1 ≤ j := by omega
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have := trunc_sq_eq (B := B) hE0 hE1 j' m K (by omega)
      rw [map_sub, sub_eq_zero] at this
      rw [← this, ih hj1]

end

lemma eq_linearCombination {A B : Matrix σ σ R} (hAB : A * B = 1) (Y : σ → MvPowerSeries σ R)
    (m : σ) : ∑ l, A m l • ∑ l', B l l' • Y l' = Y m := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have : ∀ l', ∑ l, A m l * B l l' = (A * B) m l' := fun l' => (Matrix.mul_apply).symm
  simp only [this, hAB, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

lemma subst_linearPart {G : σ → MvPowerSeries σ R} (hG : ∀ i, constantCoeff (G i) = 0)
    (c : σ → R) (f : MvPowerSeries σ R) :
    subst G (∑ l, c l • X l + f) = ∑ l, c l • G l + subst G f := by
  have hs := hasSubst_of_const hG
  rw [← substAlgHom_apply hs, map_add, map_sum]
  simp only [map_smul, substAlgHom_apply, subst_X hs]

noncomputable def limitGroup (E : σ → MvPowerSeries σ R) (A B : Matrix σ σ R) (m : σ) : MvPowerSeries σ R :=
  fun K => coeff K (square E A B (K.degree + 1) m)

lemma limit_coeff (E : σ → MvPowerSeries σ R) (A B : Matrix σ σ R) (m : σ) (K : σ →₀ ℕ) :
    coeff K (limitGroup E A B m) = coeff K (square E A B (K.degree + 1) m) := by
  rw [coeff_apply (limitGroup E A B m)]; unfold limitGroup; rfl

section
variable {E : σ → MvPowerSeries σ R} {A B : Matrix σ σ R}
    (hE0 : ∀ m, constantCoeff (E m) = 0) (hE1 : ∀ m l, coeff (Finsupp.single l 1) (E m) = A m l)
include hE0 hE1

lemma limit_basisVector (j : ℕ) (m : σ) : order (j + 1) (limitGroup E A B m - square E A B (j + 1) m) := by
  intro K hK
  rw [map_sub, limit_coeff, trunc_sq_stabilizes hE0 hE1 K m (j + 1) (by omega), sub_self]

lemma limit_const (m : σ) : constantCoeff (limitGroup E A B m) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, limit_coeff]
  simp [coeff_zero_eq_constantCoeff_apply, constantCoeff_sq hE0 hE1]

lemma limit_linear (m l : σ) : coeff (Finsupp.single l 1) (limitGroup E A B m) = B m l := by
  rw [limit_coeff, Finsupp.degree_single]
  show coeff _ (invariantMap E A B (square E A B 1) m) = _
  simp only [invariantMap, map_sum, coeff_smul, map_sub, coeff_X]
  have h2 : ∀ l', coeff (Finsupp.single l 1) (subst (square E A B 1) (nilpotencyLevel E A l')) = 0 := fun l' =>
    order_nonlinearPart hE0 hE1 l' _ (constantCoeff_sq hE0 hE1 1) _ (by rw [Finsupp.degree_single]; norm_num)
  simp only [h2, sub_zero]
  rw [Finset.sum_eq_single l]
  · simp
  · intro b _ hb; rw [if_neg]; · simp
    intro h; exact hb (Finsupp.single_left_injective one_ne_zero h).symm
  · simp

lemma limit_eq (hAB : A * B = 1) (m : σ) : subst (limitGroup E A B) (E m) = X m := by
  ext K
  have h1 := order_subst_sub (d := K.degree) (m := 1) le_rfl (limit_const (B := B) hE0 hE1)
    (constantCoeff_sq hE0 hE1 (K.degree + 1)) (fun i => limit_basisVector (B := B) hE0 hE1 K.degree i) (E m)
    (fun J hJ hJ1 => absurd ((Finsupp.degree_eq_zero_iff J).1 (by omega)) hJ) K (by omega)
  rw [map_sub, sub_eq_zero] at h1
  rw [h1]
  have hE : E m = ∑ l, A m l • X l + nilpotencyLevel E A m := by simp [nilpotencyLevel]
  rw [hE, subst_linearPart (constantCoeff_sq hE0 hE1 (K.degree + 1))]
  have hX : X m = ∑ l, A m l • square E A B (K.degree + 2) l +
      subst (square E A B (K.degree + 1)) (nilpotencyLevel E A m) := by
    show X m = ∑ l, A m l • invariantMap E A B (square E A B (K.degree + 1)) l + _
    simp only [invariantMap]
    rw [eq_linearCombination hAB (fun l' => X l' - subst (square E A B (K.degree + 1)) (nilpotencyLevel E A l')) m]
    ring
  rw [hX, map_add, map_add, map_sum, map_sum]
  refine congrArg (· + _) ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [coeff_smul, coeff_smul]
  have := trunc_sq_eq hE0 hE1 (B := B) K.degree l K (by omega)
  rw [map_sub, sub_eq_zero] at this
  rw [this]

end

theorem exists_inv (E : σ → MvPowerSeries σ R) (A B : Matrix σ σ R)
    (hE0 : ∀ m, constantCoeff (E m) = 0) (hE1 : ∀ m l, coeff (Finsupp.single l 1) (E m) = A m l)
    (hAB : A * B = 1) :
    ∃ G : σ → MvPowerSeries σ R, (∀ m, constantCoeff (G m) = 0) ∧
      (∀ m l, coeff (Finsupp.single l 1) (G m) = B m l) ∧ ∀ m, subst G (E m) = X m :=
  ⟨limitGroup E A B, limit_const hE0 hE1, limit_linear hE0 hE1, limit_eq hE0 hE1 hAB⟩

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.HigherOrderTerms.NilpotentInverse
