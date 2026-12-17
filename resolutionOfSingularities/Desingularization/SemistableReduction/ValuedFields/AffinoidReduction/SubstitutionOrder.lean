import Mathlib
open MvPowerSeries

universe u

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ConjugacyPartitions

section
variable {σ : Type} {R : Type u} [CommRing R]

def Ordering (n : ℕ) (g : MvPowerSeries σ R) : Prop := ∀ J : σ →₀ ℕ, J.degree < n → coeff J g = 0

lemma order_zero_series (n : ℕ) : Ordering n (0 : MvPowerSeries σ R) := fun J _ => by simp

lemma Ordering.mono {n m : ℕ} {g : MvPowerSeries σ R} (h : Ordering n g) (hm : m ≤ n) : Ordering m g :=
  fun J hJ => h J (lt_of_lt_of_le hJ hm)

lemma Ordering.add {n : ℕ} {g h : MvPowerSeries σ R} (hg : Ordering n g) (hh : Ordering n h) : Ordering n (g + h) :=
  fun J hJ => by rw [map_add, hg J hJ, hh J hJ, add_zero]

lemma Ordering.mul [DecidableEq σ] {n m : ℕ} {g h : MvPowerSeries σ R} (hg : Ordering n g) (hh : Ordering m h) :
    Ordering (n + m) (g * h) := by
  intro J hJ
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  have hd : x.1.degree + x.2.degree = J.degree := by rw [← hx', map_add]
  by_cases h1 : x.1.degree < n
  · rw [hg _ h1, zero_mul]
  · have h2 : x.2.degree < m := by omega
    rw [hh _ h2, mul_zero]

lemma order_one_of_constant {g : MvPowerSeries σ R} (h : constantCoeff g = 0) : Ordering 1 g := by
  intro J hJ
  have : J = 0 := by
    rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hJ; exact hJ
  rw [this, coeff_zero_eq_constantCoeff_apply, h]

lemma order_zero (g : MvPowerSeries σ R) : Ordering 0 g := fun _ hJ => absurd hJ (Nat.not_lt_zero _)

lemma Ordering.pow [DecidableEq σ] {n : ℕ} {g : MvPowerSeries σ R} (hg : Ordering n g) (e : ℕ) :
    Ordering (n * e) (g ^ e) := by
  induction e with
  | zero => simp only [mul_zero]; exact order_zero _
  | succ e ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hg

lemma order_prod_pow [DecidableEq σ] {ι : Type} (A : ι → MvPowerSeries σ R)
    (hA : ∀ i, constantCoeff (A i) = 0) (I : ι →₀ ℕ) :
    Ordering I.degree (I.prod fun s e => A s ^ e) := by
  classical
  induction I using Finsupp.induction with
  | zero => simp only [Finsupp.prod_zero_index]; exact order_zero _
  | single_add a b f ha hb ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      map_add, Finsupp.degree_single]
    have e1 : ((Finsupp.single a b).prod fun x => HPow.hPow (A x)) = A a ^ b :=
      Finsupp.prod_single_index (pow_zero _)
    rw [e1]
    have := ((order_one_of_constant (hA a)).pow b).mul ih
    simpa using this

lemma order_pow_sub [DecidableEq σ] {d : ℕ} {x y : MvPowerSeries σ R} (hx : Ordering 1 x) (hy : Ordering 1 y)
    (hxy : Ordering d (x - y)) (e : ℕ) : Ordering (d + e - 1) (x ^ e - y ^ e) := by
  induction e with
  | zero => simp only [pow_zero, sub_self]; exact order_zero_series _
  | succ e ih =>
    have hsplit : x ^ (e + 1) - y ^ (e + 1) = x ^ e * (x - y) + (x ^ e - y ^ e) * y := by ring
    rw [hsplit]
    refine Ordering.add ?_ ?_
    · have := (hx.pow e).mul hxy
      exact this.mono (by omega)
    · rcases Nat.eq_zero_or_pos e with he | he
      · subst he; simp only [pow_zero, sub_self, zero_mul]; exact order_zero_series _
      · exact (ih.mul hy).mono (by omega)

lemma order_prod_sub [DecidableEq σ] {ι : Type} {d : ℕ} (A B : ι → MvPowerSeries σ R)
    (hA : ∀ i, constantCoeff (A i) = 0) (hB : ∀ i, constantCoeff (B i) = 0)
    (hAB : ∀ i, Ordering d (A i - B i)) (I : ι →₀ ℕ) :
    Ordering (d + I.degree - 1) ((I.prod fun s e => A s ^ e) - I.prod fun s e => B s ^ e) := by
  classical
  induction I using Finsupp.induction with
  | zero => simp only [Finsupp.prod_zero_index, sub_self]; exact order_zero_series _
  | single_add a b f ha hb ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      map_add, Finsupp.degree_single]
    have e1 : ((Finsupp.single a b).prod fun x => HPow.hPow (A x)) = A a ^ b :=
      Finsupp.prod_single_index (pow_zero _)
    have e2 : ((Finsupp.single a b).prod fun x => HPow.hPow (B x)) = B a ^ b :=
      Finsupp.prod_single_index (pow_zero _)
    rw [e1, e2]
    set X1 := A a ^ b
    set Y1 := B a ^ b
    set X2 := f.prod fun s e => A s ^ e
    set Y2 := f.prod fun s e => B s ^ e
    have hsplit : X1 * X2 - Y1 * Y2 = X1 * (X2 - Y2) + (X1 - Y1) * Y2 := by ring
    rw [hsplit]
    have hX1 : Ordering b X1 := by simpa using (order_one_of_constant (hA a)).pow b
    have hY2 : Ordering f.degree Y2 := order_prod_pow B hB f
    have h1 : Ordering (d + b - 1) (X1 - Y1) :=
      order_pow_sub (order_one_of_constant (hA a)) (order_one_of_constant (hB a)) (hAB a) b
    refine Ordering.add ?_ ?_
    · rcases Nat.eq_zero_or_pos f.degree with hf | hf
      · have : f = 0 := (Finsupp.degree_eq_zero_iff f).1 hf
        subst this
        simp [X2, Y2]; exact order_zero_series _
      · exact (hX1.mul ih).mono (by omega)
    · exact (h1.mul hY2).mono (by omega)

end

section
variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq σ] {R : Type u} [CommRing R]

lemma finsum_single (g : (ι →₀ ℕ) → R) (hg : ∀ I : ι →₀ ℕ, I.degree ≠ 1 → g I = 0) :
    ∑ᶠ I, g I = ∑ b, g (Finsupp.single b 1) := by
  classical
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.image fun b => Finsupp.single b 1)]
  · rw [Finset.sum_image]
    intro x _ y _ hxy
    exact Finsupp.single_left_injective one_ne_zero hxy
  · intro I hI
    have h1 : I.degree = 1 := by
      by_contra h; exact hI (hg I h)
    have : I ∈ Set.range fun a : ι => Finsupp.single a 1 := by
      rw [Finsupp.range_single_one]; exact h1
    obtain ⟨b, rfl⟩ := this
    simp

lemma coeff_subst_linear (A : ι → MvPowerSeries σ R) (hA : ∀ i, constantCoeff (A i) = 0)
    (f : MvPowerSeries ι R) (J : σ →₀ ℕ) (hJ : J.degree = 1) :
    coeff J (subst A f) = ∑ b, coeff (Finsupp.single b 1) f * coeff J (A b) := by
  rw [coeff_subst (hasSubst_of_constantCoeff_zero hA), finsum_single]
  · refine Finset.sum_congr rfl fun b _ => ?_
    simp only [smul_eq_mul, Finsupp.prod_single_index, pow_zero, pow_one, implies_true]
  · intro I hI
    rcases Nat.lt_or_gt_of_ne hI with h | h
    · have : I = 0 := (Finsupp.degree_eq_zero_iff I).1 (by omega)
      subst this
      have hJ0 : J ≠ 0 := by rintro rfl; simp at hJ
      rw [Finsupp.prod_zero_index, coeff_one, if_neg hJ0, smul_zero]
    · rw [order_prod_pow A hA I J (by omega), smul_zero]

lemma coeff_subst_sub (A B : ι → MvPowerSeries σ R) (hA : ∀ i, constantCoeff (A i) = 0)
    (hB : ∀ i, constantCoeff (B i) = 0) (f : MvPowerSeries ι R) (J : σ →₀ ℕ) :
    coeff J (subst A f) - coeff J (subst B f) =
      ∑ᶠ I, coeff I f * coeff J ((I.prod fun s e => A s ^ e) - I.prod fun s e => B s ^ e) := by
  rw [coeff_subst (hasSubst_of_constantCoeff_zero hA), coeff_subst (hasSubst_of_constantCoeff_zero hB),
    ← finsum_sub_distrib (coeff_subst_finite (hasSubst_of_constantCoeff_zero hA) f J)
      (coeff_subst_finite (hasSubst_of_constantCoeff_zero hB) f J)]
  refine finsum_congr fun I => ?_
  rw [smul_eq_mul, smul_eq_mul, map_sub, mul_sub]

theorem subst_cancel [IsDomain R] {F : ι → MvPowerSeries ι R}
    (hF : (Matrix.of fun a b => coeff (Finsupp.single b 1) (F a)).det ≠ 0)
    {A B : ι → MvPowerSeries σ R} (hA : ∀ i, constantCoeff (A i) = 0)
    (hB : ∀ i, constantCoeff (B i) = 0) (h : ∀ a, subst A (F a) = subst B (F a)) : A = B := by
  have key : ∀ d : ℕ, ∀ i, Ordering (d + 1) (A i - B i) := by
    intro d
    induction d with
    | zero => intro i; exact order_one_of_constant (by rw [map_sub, hA, hB, sub_zero])
    | succ d ih =>
      intro i J hJ
      rcases Nat.lt_or_ge J.degree (d + 1) with hlt | hge
      · exact ih i J hlt
      · have hJd : J.degree = d + 1 := by omega
        set v : ι → R := fun b => coeff J (A b - B b) with hv
        have hMv : (Matrix.of fun a b => coeff (Finsupp.single b 1) (F a)).mulVec v = 0 := by
          funext a
          have h0 := coeff_subst_sub A B hA hB (F a) J
          rw [h a, sub_self, finsum_single] at h0
          · rw [Matrix.mulVec, dotProduct, Pi.zero_apply, h0]
            refine Finset.sum_congr rfl fun b _ => ?_
            simp only [hv, Finsupp.prod_single_index, pow_zero, pow_one, Matrix.of_apply]
          · intro I hI
            rcases Nat.lt_or_gt_of_ne hI with h1 | h1
            · have : I = 0 := (Finsupp.degree_eq_zero_iff I).1 (by omega)
              subst this
              simp
            · have := order_prod_sub A B hA hB ih I J (by omega)
              rw [this, mul_zero]
        have := Matrix.eq_zero_of_mulVec_eq_zero hF hMv
        exact congrFun this i
  funext i
  ext J
  have := key J.degree i J (Nat.lt_succ_self _)
  rwa [map_sub, sub_eq_zero] at this

end

section
variable {ι σ : Type} [DecidableEq σ] {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma isIntegral_mul {f g : MvPowerSeries σ Q} (hf : ∀ I, ‖coeff I f‖ ≤ 1) (hg : ∀ I, ‖coeff I g‖ ≤ 1) :
    ∀ I, ‖coeff I (f * g)‖ ≤ 1 := by
  intro I
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ (hf _) (norm_nonneg _) (hg _)

lemma isIntegral_one : ∀ I, ‖coeff I (1 : MvPowerSeries σ Q)‖ ≤ 1 := by
  intro I; rw [coeff_one]; split_ifs <;> simp

lemma isIntegral_pow {f : MvPowerSeries σ Q} (hf : ∀ I, ‖coeff I f‖ ≤ 1) (e : ℕ) :
    ∀ I, ‖coeff I (f ^ e)‖ ≤ 1 := by
  induction e with
  | zero => rw [pow_zero]; exact isIntegral_one
  | succ e ih => rw [pow_succ]; exact isIntegral_mul ih hf

lemma isIntegral_prod_pow (A : ι → MvPowerSeries σ Q) (hA : ∀ i I, ‖coeff I (A i)‖ ≤ 1) (I : ι →₀ ℕ) :
    ∀ J, ‖coeff J (I.prod fun s e => A s ^ e)‖ ≤ 1 := by
  classical
  induction I using Finsupp.induction with
  | zero => rw [Finsupp.prod_zero_index]; exact isIntegral_one
  | single_add a b f ha hb ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    have e1 : ((Finsupp.single a b).prod fun x => HPow.hPow (A x)) = A a ^ b :=
      Finsupp.prod_single_index (pow_zero _)
    rw [e1]
    exact isIntegral_mul (isIntegral_pow (hA a) b) ih

lemma exists_coeff_subst_le [Finite ι] (A : ι → MvPowerSeries σ Q) (hA : ∀ i I, ‖coeff I (A i)‖ ≤ 1)
    (h0 : ∀ i, constantCoeff (A i) = 0) (f : MvPowerSeries ι Q) (J : σ →₀ ℕ) :
    ∃ I, ‖coeff J (subst A f)‖ ≤ ‖coeff I f‖ := by
  have hs := hasSubst_of_constantCoeff_zero h0
  rw [coeff_subst hs, finsum_eq_sum _ (coeff_subst_finite hs f J)]
  obtain ⟨I, -, hI⟩ := IsUltrametricDist.exists_norm_finsetSum_le
    (coeff_subst_finite hs f J).toFinset fun d => coeff d f • coeff J (d.prod fun s e => A s ^ e)
  refine ⟨I, hI.trans ?_⟩
  rw [smul_eq_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (isIntegral_prod_pow A hA I J)

lemma coeff_subst_le [Finite ι] (A : ι → MvPowerSeries σ Q) (hA : ∀ i I, ‖coeff I (A i)‖ ≤ 1)
    (h0 : ∀ i, constantCoeff (A i) = 0) {f : MvPowerSeries ι Q} {C : ℝ} (hf : ∀ I, ‖coeff I f‖ ≤ C)
    (J : σ →₀ ℕ) : ‖coeff J (subst A f)‖ ≤ C := by
  obtain ⟨I, hI⟩ := exists_coeff_subst_le A hA h0 f J
  exact hI.trans (hf I)

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ConjugacyPartitions
