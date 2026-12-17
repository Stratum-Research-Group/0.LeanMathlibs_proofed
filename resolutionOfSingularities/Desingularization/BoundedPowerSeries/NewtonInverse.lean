import Mathlib

universe u
namespace Desingularization.PolydiscAutomorphisms.SubstitutionInverse
open MvPowerSeries

variable {R : Type u} [CommRing R] {σ : Type} [Fintype σ] [DecidableEq σ]

def OrderGE (d : ℕ) (f : MvPowerSeries σ R) : Prop :=
  ∀ K : σ →₀ ℕ, K.degree < d → coeff K f = 0

lemma OrderGE.mono {d e : ℕ} {f : MvPowerSeries σ R} (h : OrderGE d f) (he : e ≤ d) : OrderGE e f :=
  fun K hK => h K (lt_of_lt_of_le hK he)

lemma OrderGE.add {d : ℕ} {f g : MvPowerSeries σ R} (hf : OrderGE d f) (hg : OrderGE d g) :
    OrderGE d (f + g) := fun K hK => by rw [map_add, hf K hK, hg K hK, add_zero]

lemma OrderGE.sub {d : ℕ} {f g : MvPowerSeries σ R} (hf : OrderGE d f) (hg : OrderGE d g) :
    OrderGE d (f - g) := fun K hK => by rw [map_sub, hf K hK, hg K hK, sub_zero]

lemma OrderGE.smul {d : ℕ} {f : MvPowerSeries σ R} (hf : OrderGE d f) (c : R) :
    OrderGE d (c • f) := fun K hK => by rw [coeff_smul, hf K hK, mul_zero]

lemma orderGE_zero_right (d : ℕ) : OrderGE d (0 : MvPowerSeries σ R) := fun K _ => map_zero _

lemma orderGE_zero_left (f : MvPowerSeries σ R) : OrderGE 0 f := fun K hK => absurd hK (Nat.not_lt_zero _)

lemma OrderGE.sum {d : ℕ} {ι : Type*} (s : Finset ι) {f : ι → MvPowerSeries σ R}
    (h : ∀ i ∈ s, OrderGE d (f i)) : OrderGE d (∑ i ∈ s, f i) := fun K hK => by
  rw [map_sum]; exact Finset.sum_eq_zero fun i hi => h i hi K hK

lemma OrderGE.mul {a b : ℕ} {f g : MvPowerSeries σ R} (hf : OrderGE a f) (hg : OrderGE b g) :
    OrderGE (a + b) (f * g) := by
  intro K hK
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have hdeg : x.1.degree + x.2.degree = K.degree := by rw [← hx, map_add]
  rcases lt_or_ge x.1.degree a with h1 | h1
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

lemma orderGE_one_of_constantCoeff_eq_zero {f : MvPowerSeries σ R} (h : constantCoeff f = 0) : OrderGE 1 f := by
  intro K hK
  have : K = 0 := by
    have h0 : K.degree = 0 := by omega
    exact (Finsupp.degree_eq_zero_iff K).1 h0
  subst this; simpa using h

lemma OrderGE.pow {f : MvPowerSeries σ R} (hf : OrderGE 1 f) : ∀ e : ℕ, OrderGE e (f ^ e)
  | 0 => orderGE_zero_left _
  | e + 1 => by rw [pow_succ, add_comm]; exact (OrderGE.pow hf e).mul hf |>.mono (by omega)

lemma orderGE_pow_sub_pow {d : ℕ} {x y : MvPowerSeries σ R} (hd : OrderGE (d + 1) (x - y))
    (hx : OrderGE 1 x) (hy : OrderGE 1 y) : ∀ e : ℕ, OrderGE (d + e) (x ^ e - y ^ e)
  | 0 => by simpa using orderGE_zero_right (R := R) (σ := σ) d
  | e + 1 => by
    have h1 := hd.mul (hx.pow e)
    have h2 := hy.mul (orderGE_pow_sub_pow hd hx hy e)
    have : x ^ (e + 1) - y ^ (e + 1) = (x - y) * x ^ e + y * (x ^ e - y ^ e) := by ring
    rw [this]
    exact (h1.mono (by omega)).add (h2.mono (by omega))

lemma orderGE_prod_pow_sub_prod_pow {d : ℕ} {a b : σ → MvPowerSeries σ R}
    (hd : ∀ i, OrderGE (d + 1) (a i - b i)) (ha : ∀ i, OrderGE 1 (a i)) (hb : ∀ i, OrderGE 1 (b i))
    (J : σ →₀ ℕ) (s : Finset σ) :
    OrderGE (d + ∑ i ∈ s, J i) ((∏ i ∈ s, a i ^ J i) - ∏ i ∈ s, b i ^ J i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using orderGE_zero_right (R := R) (σ := σ) d
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have hA : OrderGE (∑ j ∈ s, J j) (∏ j ∈ s, a j ^ J j) := by
      clear ih hi
      induction s using Finset.induction_on with
      | empty => simpa using orderGE_zero_left (R := R) (σ := σ) 1
      | insert j s hj ih' =>
        rw [Finset.prod_insert hj, Finset.sum_insert hj]; exact ((ha j).pow _).mul ih'
    have h1 := (orderGE_pow_sub_pow (hd i) (ha i) (hb i) (J i)).mul hA
    have h2 := ((hb i).pow (J i)).mul ih
    have : a i ^ J i * ∏ j ∈ s, a j ^ J j - b i ^ J i * ∏ j ∈ s, b j ^ J j =
        (a i ^ J i - b i ^ J i) * ∏ j ∈ s, a j ^ J j +
          b i ^ J i * ((∏ j ∈ s, a j ^ J j) - ∏ j ∈ s, b j ^ J j) := by ring
    rw [this]
    exact (h1.mono (by omega)).add (h2.mono (by omega))

lemma hasSubst_of_constantCoeff_eq_zero {a : σ → MvPowerSeries σ R} (h : ∀ i, constantCoeff (a i) = 0) :
    HasSubst a := ⟨fun s => by rw [h s]; exact IsNilpotent.zero, fun _ => Set.toFinite _⟩

lemma finsuppProd_pow_eq_prod (a : σ → MvPowerSeries σ R) (J : σ →₀ ℕ) :
    (J.prod fun s e => a s ^ e) = ∏ i, a i ^ J i :=
  Finsupp.prod_fintype _ _ (fun _ => pow_zero _)

lemma orderGE_subst_sub_subst {d m : ℕ} (hm : 1 ≤ m) {a b : σ → MvPowerSeries σ R}
    (ha0 : ∀ i, constantCoeff (a i) = 0) (hb0 : ∀ i, constantCoeff (b i) = 0)
    (hd : ∀ i, OrderGE (d + 1) (a i - b i)) (f : MvPowerSeries σ R)
    (hf : ∀ J : σ →₀ ℕ, J ≠ 0 → J.degree < m → coeff J f = 0) :
    OrderGE (d + m) (subst a f - subst b f) := by
  intro K hK
  rw [map_sub, coeff_subst (hasSubst_of_constantCoeff_eq_zero ha0), coeff_subst (hasSubst_of_constantCoeff_eq_zero hb0),
    ← finsum_sub_distrib (coeff_subst_finite (hasSubst_of_constantCoeff_eq_zero ha0) f K)
      (coeff_subst_finite (hasSubst_of_constantCoeff_eq_zero hb0) f K)]
  refine finsum_eq_zero_of_forall_eq_zero fun J => ?_
  rw [← smul_sub, ← map_sub, finsuppProd_pow_eq_prod, finsuppProd_pow_eq_prod]
  by_cases hJ0 : J = 0
  · subst hJ0; simp
  by_cases hJm : J.degree < m
  · rw [hf J hJ0 hJm, zero_smul]
  · have := orderGE_prod_pow_sub_prod_pow hd (fun i => orderGE_one_of_constantCoeff_eq_zero (ha0 i)) (fun i => orderGE_one_of_constantCoeff_eq_zero (hb0 i)) J
      Finset.univ
    rw [← Finsupp.degree_eq_sum] at this
    rw [this K (by omega), smul_zero]

lemma exists_eq_single_of_degree_eq_one (J : σ →₀ ℕ) (h : J.degree = 1) : ∃ l, J = Finsupp.single l 1 := by
  classical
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

noncomputable def nonlinearPart (m : σ) : MvPowerSeries σ R := E m - ∑ l, A m l • X l

noncomputable def newtonStep (G : σ → MvPowerSeries σ R) : σ → MvPowerSeries σ R :=
  fun m => ∑ l, B m l • (X l - subst G (nonlinearPart E A l))

noncomputable def newtonIterate : ℕ → σ → MvPowerSeries σ R
  | 0 => 0
  | k + 1 => newtonStep E A B (newtonIterate k)

variable {E A B}
variable (hE0 : ∀ m, constantCoeff (E m) = 0)
  (hE1 : ∀ m l, coeff (Finsupp.single l 1) (E m) = A m l)
include hE0 hE1

lemma coeff_nonlinearPart_of_degree_lt_two (m : σ) (J : σ →₀ ℕ) (hJ : J ≠ 0) (hJ2 : J.degree < 2) :
    coeff J (nonlinearPart E A m) = 0 := by
  classical
  have h1 : J.degree = 1 := by
    have : J.degree ≠ 0 := fun h => hJ ((Finsupp.degree_eq_zero_iff J).1 h)
    omega
  obtain ⟨l, rfl⟩ := exists_eq_single_of_degree_eq_one J h1
  simp only [nonlinearPart, map_sub, map_sum, coeff_smul, coeff_X, hE1]
  rw [Finset.sum_eq_single l]
  · simp
  · intro b _ hb
    rw [if_neg]; · simp
    intro h; exact hb (Finsupp.single_left_injective one_ne_zero h).symm
  · simp

lemma constantCoeff_nonlinearPart (m : σ) : constantCoeff (nonlinearPart E A m) = 0 := by
  simp [nonlinearPart, hE0, map_sum]

lemma orderGE_two_subst_nonlinearPart (m : σ) (G : σ → MvPowerSeries σ R) (hG : ∀ i, constantCoeff (G i) = 0) :
    OrderGE 2 (subst G (nonlinearPart E A m)) := by
  have := orderGE_subst_sub_subst (d := 0) (m := 2) (by norm_num) hG (fun _ => map_zero _)
    (fun i => by simpa using orderGE_one_of_constantCoeff_eq_zero (hG i)) (nonlinearPart E A m) (coeff_nonlinearPart_of_degree_lt_two hE0 hE1 m)
  intro K hK
  have h0 : coeff K (subst (fun _ : σ => (0 : MvPowerSeries σ R)) (nonlinearPart E A m)) = 0 := by
    rw [coeff_subst HasSubst.zero]
    refine finsum_eq_zero_of_forall_eq_zero fun J => ?_
    by_cases hJ : J = 0
    · subst hJ; simp [coeff_zero_eq_constantCoeff_apply, constantCoeff_nonlinearPart hE0 hE1]
    · obtain ⟨i, hi⟩ : ∃ i, J i ≠ 0 := by
        by_contra hc; push Not at hc; exact hJ (Finsupp.ext hc)
      rw [finsuppProd_pow_eq_prod, Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi), map_zero, smul_zero]
  have := this K (by omega)
  rwa [map_sub, h0, sub_zero] at this

lemma constantCoeff_newtonStep (G : σ → MvPowerSeries σ R) (hG : ∀ i, constantCoeff (G i) = 0) (m : σ) :
    constantCoeff (newtonStep E A B G m) = 0 := by
  simp only [newtonStep, map_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [smul_eq_C_mul, map_mul, map_sub, constantCoeff_X,
    constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_eq_zero hG) hG (constantCoeff_nonlinearPart hE0 hE1 _), sub_zero, mul_zero]

lemma constantCoeff_newtonIterate : ∀ k m, constantCoeff (newtonIterate E A B k m) = 0
  | 0, m => by simp [newtonIterate]
  | k + 1, m => constantCoeff_newtonStep hE0 hE1 _ (constantCoeff_newtonIterate k) m

lemma orderGE_newtonStep_sub {d : ℕ} (G G' : σ → MvPowerSeries σ R) (hG : ∀ i, constantCoeff (G i) = 0)
    (hG' : ∀ i, constantCoeff (G' i) = 0) (hd : ∀ i, OrderGE (d + 1) (G i - G' i)) (m : σ) :
    OrderGE (d + 2) (newtonStep E A B G m - newtonStep E A B G' m) := by
  simp only [newtonStep, ← Finset.sum_sub_distrib, ← smul_sub]
  refine OrderGE.sum _ fun l _ => OrderGE.smul ?_ _
  have := orderGE_subst_sub_subst (m := 2) (by norm_num) hG hG' hd (nonlinearPart E A l) (coeff_nonlinearPart_of_degree_lt_two hE0 hE1 l)
  have h : X l - subst G (nonlinearPart E A l) - (X l - subst G' (nonlinearPart E A l)) =
      -(subst G (nonlinearPart E A l) - subst G' (nonlinearPart E A l)) := by ring
  rw [h]; intro K hK; rw [map_neg, this K hK, neg_zero]

lemma orderGE_newtonIterate_sub_succ : ∀ k m, OrderGE (k + 1) (newtonIterate E A B (k + 1) m - newtonIterate E A B (k + 2) m)
  | 0, m => (orderGE_one_of_constantCoeff_eq_zero (constantCoeff_newtonIterate hE0 hE1 1 m)).sub (orderGE_one_of_constantCoeff_eq_zero (constantCoeff_newtonIterate hE0 hE1 2 m))
  | k + 1, m => orderGE_newtonStep_sub hE0 hE1 _ _ (constantCoeff_newtonIterate hE0 hE1 _) (constantCoeff_newtonIterate hE0 hE1 _) (orderGE_newtonIterate_sub_succ k) m

lemma coeff_newtonIterate_eq_of_degree_lt (K : σ →₀ ℕ) (m : σ) :
    ∀ j, K.degree + 1 ≤ j → coeff K (newtonIterate E A B j m) = coeff K (newtonIterate E A B (K.degree + 1) m) := by
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hj with h | h
    · rw [h]
    · have hj1 : K.degree + 1 ≤ j := by omega
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have := orderGE_newtonIterate_sub_succ (B := B) hE0 hE1 j' m K (by omega)
      rw [map_sub, sub_eq_zero] at this
      rw [← this, ih hj1]

end

lemma sum_smul_sum_smul_of_mul_eq_one {A B : Matrix σ σ R} (hAB : A * B = 1) (Y : σ → MvPowerSeries σ R)
    (m : σ) : ∑ l, A m l • ∑ l', B l l' • Y l' = Y m := by
  classical
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have : ∀ l', ∑ l, A m l * B l l' = (A * B) m l' := fun l' => (Matrix.mul_apply).symm
  simp only [this, hAB, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

lemma subst_sum_smul_X_add {G : σ → MvPowerSeries σ R} (hG : ∀ i, constantCoeff (G i) = 0)
    (c : σ → R) (f : MvPowerSeries σ R) :
    subst G (∑ l, c l • X l + f) = ∑ l, c l • G l + subst G f := by
  have hs := hasSubst_of_constantCoeff_eq_zero hG
  rw [← substAlgHom_apply hs, map_add, map_sum]
  simp only [map_smul, substAlgHom_apply, subst_X hs]

noncomputable def newtonInverse (E : σ → MvPowerSeries σ R) (A B : Matrix σ σ R)
    (m : σ) : MvPowerSeries σ R := fun K => coeff K (newtonIterate E A B (K.degree + 1) m)

lemma coeff_newtonInverse (E : σ → MvPowerSeries σ R) (A B : Matrix σ σ R) (m : σ)
    (K : σ →₀ ℕ) : coeff K (newtonInverse E A B m) = coeff K (newtonIterate E A B (K.degree + 1) m) := by
  rw [coeff_apply]; unfold newtonInverse; exact rfl

lemma newtonIterate_succ (E : σ → MvPowerSeries σ R) (A B : Matrix σ σ R) (k : ℕ) :
    newtonIterate E A B (k + 1) = newtonStep E A B (newtonIterate E A B k) := rfl

theorem exists_subst_eq_X_of_mul_eq_one (E : σ → MvPowerSeries σ R) (A B : Matrix σ σ R)
    (hE0 : ∀ m, constantCoeff (E m) = 0) (hE1 : ∀ m l, coeff (Finsupp.single l 1) (E m) = A m l)
    (hAB : A * B = 1) :
    ∃ G : σ → MvPowerSeries σ R, (∀ m, constantCoeff (G m) = 0) ∧
      (∀ m l, coeff (Finsupp.single l 1) (G m) = B m l) ∧ ∀ m, subst G (E m) = X m := by
  classical
  have hGj : ∀ j m, OrderGE (j + 1) (newtonInverse E A B m - newtonIterate E A B (j + 1) m) := by
    intro j m K hK
    rw [map_sub, coeff_newtonInverse, coeff_newtonIterate_eq_of_degree_lt hE0 hE1 K m (j + 1) (by omega), sub_self]
  have hG0 : ∀ m, constantCoeff (newtonInverse E A B m) = 0 := fun m => by
    have := hGj 0 m 0 (by simp)
    rw [map_sub, sub_eq_zero, coeff_zero_eq_constantCoeff_apply,
      coeff_zero_eq_constantCoeff_apply] at this
    rw [this, constantCoeff_newtonIterate hE0 hE1]
  refine ⟨newtonInverse E A B, hG0, fun m l => ?_, fun m => ?_⟩
  · have h2 : ∀ l', coeff (Finsupp.single l 1) (subst (newtonIterate E A B 1) (nonlinearPart E A l')) = 0 := fun l' =>
      orderGE_two_subst_nonlinearPart hE0 hE1 l' _ (constantCoeff_newtonIterate hE0 hE1 1) _ (by rw [Finsupp.degree_single]; norm_num)
    have := hGj 1 m (Finsupp.single l 1) (by rw [Finsupp.degree_single]; norm_num)
    rw [map_sub, sub_eq_zero] at this
    rw [this, newtonIterate_succ]
    simp only [newtonStep, map_sum, coeff_smul, map_sub, coeff_X, h2, sub_zero]
    rw [Finset.sum_eq_single l]
    · simp
    · intro b _ hb; rw [if_neg]; · simp
      intro h; exact hb (Finsupp.single_left_injective one_ne_zero h).symm
    · simp
  · ext K
    set j := K.degree
    have h1 := orderGE_subst_sub_subst (d := j) (m := 1) le_rfl hG0 (constantCoeff_newtonIterate hE0 hE1 (j + 1))
      (fun i => hGj j i) (E m) (fun J hJ hJ1 => absurd ((Finsupp.degree_eq_zero_iff J).1 (by omega)) hJ)
      K (by omega)
    rw [map_sub, sub_eq_zero] at h1
    rw [h1]
    have hE : E m = ∑ l, A m l • X l + nonlinearPart E A m := by simp [nonlinearPart]
    rw [hE, subst_sum_smul_X_add (constantCoeff_newtonIterate hE0 hE1 (j + 1))]
    have hX : X m = ∑ l, A m l • newtonIterate E A B (j + 2) l + subst (newtonIterate E A B (j + 1)) (nonlinearPart E A m) := by
      rw [newtonIterate_succ]
      simp only [newtonStep]
      rw [sum_smul_sum_smul_of_mul_eq_one hAB (fun l' => X l' - subst (newtonIterate E A B (j + 1)) (nonlinearPart E A l')) m, sub_add_cancel]
    have hsum : ∑ l, coeff K (A m l • newtonIterate E A B (j + 1) l) = ∑ l, coeff K (A m l • newtonIterate E A B (j + 2) l) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      have := orderGE_newtonIterate_sub_succ hE0 hE1 (B := B) j l K (by omega)
      rw [map_sub, sub_eq_zero] at this
      rw [coeff_smul, coeff_smul, this]
    rw [hX, map_add, map_add, map_sum, map_sum, hsum]

end Desingularization.PolydiscAutomorphisms.SubstitutionInverse
