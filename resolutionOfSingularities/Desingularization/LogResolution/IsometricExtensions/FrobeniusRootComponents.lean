import Desingularization.LogResolution.IsometricExtensions.CoefficientMinorsIsometry
open scoped NNReal
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.IntegralCoefficientBounds

section
variable {P : Type u} [Field P] {p : ℕ} [Fact p.Prime] [CharP P p] [PerfectRing P p] {m : ℕ}
  (N : ℕ)

noncomputable def exponentOfFin (K : Fin m → Fin (p ^ N)) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun l => (K l : ℕ)

noncomputable def iterFrobeniusRootComponent (f : MvPowerSeries (Fin m) P) (K : Fin m → Fin (p ^ N)) :
    MvPowerSeries (Fin m) P :=
  fun L => (iterateFrobeniusEquiv P p N).symm (coeff (exponentOfFin N K + p ^ N • L) f)

lemma coeff_iterFrobeniusRootComponent (f : MvPowerSeries (Fin m) P) (K : Fin m → Fin (p ^ N)) (L : Fin m →₀ ℕ) :
    coeff L (iterFrobeniusRootComponent N f K) = (iterateFrobeniusEquiv P p N).symm (coeff (exponentOfFin N K + p ^ N • L) f) := rfl

lemma iterateFrobeniusEquiv_symm_pow (c : P) : ((iterateFrobeniusEquiv P p N).symm c) ^ p ^ N = c := by
  have := (iterateFrobeniusEquiv P p N).apply_symm_apply c
  rwa [iterateFrobeniusEquiv_apply, iterateFrobenius_def] at this

omit [PerfectRing P p] in
lemma coeff_pow_char_pow_eq_coeff_expand_pow (g : MvPowerSeries (Fin m) P) (L : Fin m →₀ ℕ) :
    coeff L (g ^ p ^ N) = (coeff L (expand (p ^ N)
      (pow_ne_zero N (Fact.out : p.Prime).ne_zero) g)) ^ p ^ N := by
  haveI : ExpChar P p := ExpChar.prime (Fact.out : p.Prime)
  rw [← map_iterateFrobenius_expand p (Fact.out : p.Prime).ne_zero g N, coeff_map,
    iterateFrobenius_def]

lemma eq_sum_monomial_mul_iterFrobeniusRootComponent_pow (f : MvPowerSeries (Fin m) P) :
    f = ∑ K : Fin m → Fin (p ^ N), monomial (exponentOfFin N K) (1 : P) * iterFrobeniusRootComponent N f K ^ p ^ N := by
  classical
  have hp := (Fact.out : p.Prime)
  have hq : 0 < p ^ N := pow_pos hp.pos N
  ext I
  rw [map_sum]
  let K0 : Fin m → Fin (p ^ N) := fun l => ⟨I l % p ^ N, Nat.mod_lt _ hq⟩
  let Jq : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun l => I l / p ^ N
  have hK0 : exponentOfFin N K0 ≤ I := fun l => by simp [exponentOfFin, K0, Nat.mod_le]
  have hIq : I - exponentOfFin N K0 = p ^ N • Jq := by
    ext l
    simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.smul_apply, smul_eq_mul, exponentOfFin, K0, Jq,
      Finsupp.coe_equivFunOnFinite_symm]
    have := Nat.div_add_mod (I l) (p ^ N)
    omega
  have hI : exponentOfFin N K0 + p ^ N • Jq = I := by rw [← hIq]; exact add_tsub_cancel_of_le hK0
  rw [Finset.sum_eq_single K0]
  · rw [coeff_monomial_mul, if_pos hK0, one_mul, coeff_pow_char_pow_eq_coeff_expand_pow, hIq, coeff_expand_smul, coeff_iterFrobeniusRootComponent, hI,
      iterateFrobeniusEquiv_symm_pow]
  · intro K _ hK
    rw [coeff_monomial_mul]
    split_ifs with hle
    · rw [one_mul, coeff_pow_char_pow_eq_coeff_expand_pow]
      obtain ⟨l, hl⟩ : ∃ l, K l ≠ K0 l := by
        by_contra h; push Not at h; exact hK (funext h)
      have hnd : ¬ p ^ N ∣ (I - exponentOfFin N K) l := by
        intro hd
        apply hl; ext
        have hle' := hle l
        simp only [exponentOfFin, Finsupp.coe_equivFunOnFinite_symm] at hle'
        simp only [Finsupp.coe_tsub, Pi.sub_apply, exponentOfFin, Finsupp.coe_equivFunOnFinite_symm] at hd
        simp only [K0]
        have h1 := (K l).2
        obtain ⟨c, hc⟩ := hd
        have : I l = K l + p ^ N * c := by omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
      rw [coeff_expand_of_not_dvd (p ^ N) (pow_ne_zero N hp.ne_zero) _ hnd,
        zero_pow (pow_ne_zero _ hp.ne_zero)]
    · rfl
  · intro h; exact absurd (Finset.mem_univ K0) h

lemma prod_X_pow_eq_monomial (e : Fin m → ℕ) :
    ∏ l, (X l : MvPowerSeries (Fin m) P) ^ e l =
      monomial (Finsupp.equivFunOnFinite.symm e) 1 := by
  classical
  have : Finsupp.equivFunOnFinite.symm e = ∑ l, Finsupp.single l (e l) := by
    ext l'; simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [this]
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp [monomial_zero_eq_C]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X_pow_eq, monomial_mul_monomial, one_mul]

end


section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [Fact p.Prime] [CharP P p]
  [PerfectRing P p] {m : ℕ} {O : Subalgebra P (MvPowerSeries (Fin m) P)}
  {E : Type u} [Field E] [CharP E p]

omit [IsUltrametricDist P] [CharP P p] [PerfectRing P p] in
lemma coeff_apply_pow_char_pow_eq_zero (tay : E →+* MvPowerSeries (Fin m) E) (N : ℕ) (a : E) (J : Fin m →₀ ℕ)
    (hJ0 : J ≠ 0) (hJ : ∀ l, J l < p ^ N) : coeff J (tay (a ^ p ^ N)) = 0 := by
  haveI : ExpChar E p := ExpChar.prime (Fact.out : p.Prime)
  rw [map_pow, ← map_iterateFrobenius_expand p (Fact.out : p.Prime).ne_zero (tay a) N, coeff_map]
  obtain ⟨l, hl⟩ : ∃ l, J l ≠ 0 := by
    by_contra h; push Not at h; exact hJ0 (Finsupp.ext h)
  have hnd : ¬ p ^ N ∣ J l := fun hd => hl (Nat.eq_zero_of_dvd_of_lt hd (hJ l))
  rw [coeff_expand_of_not_dvd _ _ _ hnd, map_zero]

lemma hasBoundedCoeffs_iterFrobeniusRootComponent {f : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (N : ℕ) (K : Fin m → Fin (p ^ N)) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (iterFrobeniusRootComponent N f K) := by
  obtain ⟨C0, hC⟩ := hf
  refine ⟨max 1 C0, fun J => ?_⟩
  rw [coeff_iterFrobeniusRootComponent]
  set t := ‖(iterateFrobeniusEquiv P p N).symm (coeff (exponentOfFin N K + p ^ N • J) f)‖
  have ht : t ^ p ^ N ≤ C0 := by
    rw [← norm_pow, iterateFrobeniusEquiv_symm_pow]; exact hC _
  by_cases h1 : t ≤ 1
  · exact h1.trans (le_max_left _ _)
  · push Not at h1
    exact ((le_self_pow₀ h1.le (pow_ne_zero N (Fact.out : p.Prime).ne_zero)).trans ht).trans
      (le_max_right _ _)

lemma coeffNormLe_iterFrobeniusRootComponent {f : MvPowerSeries (Fin m) P} (hf : CoeffNormLe 1 f) (N : ℕ) (K : Fin m → Fin (p ^ N)) :
    CoeffNormLe 1 (iterFrobeniusRootComponent N f K) := by
  intro J
  rw [coeff_iterFrobeniusRootComponent]
  set t := ‖(iterateFrobeniusEquiv P p N).symm (coeff (exponentOfFin N K + p ^ N • J) f)‖
  have ht : t ^ p ^ N ≤ 1 := by rw [← norm_pow, iterateFrobeniusEquiv_symm_pow]; exact hf _
  by_contra h1
  push Not at h1
  have := one_lt_pow₀ h1 (pow_ne_zero N (Fact.out : p.Prime).ne_zero)
  linarith

variable (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (u : Fin m → O)

noncomputable def iterFrobeniusRootComponentBounded (N : ℕ) (f : O) (K : Fin m → Fin (p ^ N)) : O :=
  ⟨iterFrobeniusRootComponent N (f : MvPowerSeries (Fin m) P) K, (hO _).2 (hasBoundedCoeffs_iterFrobeniusRootComponent ((hO _).1 f.2) N K)⟩

noncomputable def taylorMonomial (N : ℕ) (K : Fin m → Fin (p ^ N)) : MvPowerSeries (Fin m) O :=
  ∏ l, (C (u l) + X l) ^ (K l : ℕ)

noncomputable def taylorCoeff (N : ℕ) (f : O) (J : Fin m →₀ ℕ) : O :=
  ∑ K : Fin m → Fin (p ^ N), coeff J (taylorMonomial u N K) * iterFrobeniusRootComponentBounded hO N f K ^ p ^ N

variable {hO u}

lemma eq_sum_prod_pow_mul_iterFrobeniusRootComponentBounded (hu : ∀ l, (u l : MvPowerSeries (Fin m) P) = X l) (N : ℕ) (f : O) :
    f = ∑ K : Fin m → Fin (p ^ N), (∏ l, u l ^ (K l : ℕ)) * iterFrobeniusRootComponentBounded hO N f K ^ p ^ N := by
  apply Subtype.ext
  conv_lhs => rw [eq_sum_monomial_mul_iterFrobeniusRootComponent_pow N (f : MvPowerSeries (Fin m) P)]
  simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
    SubmonoidClass.coe_finsetProd, hu, iterFrobeniusRootComponentBounded]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [prod_X_pow_eq_monomial]; rfl

end


section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [Fact p.Prime] [CharP P p]
  [PerfectRing P p] {m : ℕ} {O : Subalgebra P (MvPowerSeries (Fin m) P)}
  {E : Type u} [Field E] [CharP E p] {hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} {u : Fin m → O}

omit [NormedField P] [IsUltrametricDist P] [CharP P p] [PerfectRing P p] in
lemma coeff_pow_char_pow_eq_zero (g : MvPowerSeries (Fin m) E) (N : ℕ) (J : Fin m →₀ ℕ)
    (hJ0 : J ≠ 0) (hJ : ∀ l, J l < p ^ N) : coeff J (g ^ p ^ N) = 0 := by
  haveI : ExpChar E p := ExpChar.prime (Fact.out : p.Prime)
  rw [← map_iterateFrobenius_expand p (Fact.out : p.Prime).ne_zero g N, coeff_map]
  obtain ⟨l, hl⟩ : ∃ l, J l ≠ 0 := by
    by_contra h; push Not at h; exact hJ0 (Finsupp.ext h)
  have hnd : ¬ p ^ N ∣ J l := fun hd => hl (Nat.eq_zero_of_dvd_of_lt hd (hJ l))
  rw [coeff_expand_of_not_dvd _ _ _ hnd, map_zero]

variable (hu : ∀ l, (u l : MvPowerSeries (Fin m) P) = X l)
include hu

theorem coeff_taylor_apply_eq_taylorCoeff (ψ : O →+* E) (tay : E →+* MvPowerSeries (Fin m) E)
    (htc : ∀ x, constantCoeff (tay x) = x) (htu : ∀ l, tay (ψ (u l)) = C (ψ (u l)) + X l)
    (N : ℕ) (f : O) (J : Fin m →₀ ℕ) (hJ : ∀ l, J l < p ^ N) :
    coeff J (tay (ψ f)) = ψ (taylorCoeff hO u N f J) := by
  classical
  conv_lhs => rw [eq_sum_prod_pow_mul_iterFrobeniusRootComponentBounded (hO := hO) hu N f]
  simp only [map_sum, map_mul, map_pow, map_prod, taylorCoeff]
  refine Finset.sum_congr rfl fun K _ => ?_
  have hW : map ψ (taylorMonomial u N K) = ∏ l, tay (ψ (u l)) ^ (K l : ℕ) := by
    simp [taylorMonomial, htu, map_prod]
  rw [coeff_mul, Finset.sum_eq_single (J, 0)]
  · rw [← hW, coeff_map, coeff_zero_eq_constantCoeff_apply, map_pow, htc]
  · rintro ⟨J1, J2⟩ hmem hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hmem
    simp only at hmem
    have hJ2 : J2 ≠ 0 := by
      rintro rfl; apply hne; rw [add_zero] at hmem; rw [hmem]
    have hle : ∀ l, J2 l < p ^ N := fun l => by
      have := congrArg (fun F => F l) hmem
      simp only [Finsupp.coe_add, Pi.add_apply] at this
      have := hJ l; omega
    rw [coeff_pow_char_pow_eq_zero _ N J2 hJ2 hle, mul_zero]
  · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero J)) h

theorem constantCoeff_taylorCoeff (N : ℕ) (f : O) (J : Fin m →₀ ℕ) (hJ : ∀ l, J l < p ^ N) :
    constantCoeff (taylorCoeff hO u N f J : MvPowerSeries (Fin m) P) =
      coeff J (f : MvPowerSeries (Fin m) P) := by
  classical
  set φ : O →+* P := (constantCoeff (σ := Fin m) (R := P)).comp (O.val : O →+* MvPowerSeries (Fin m) P)
    with hφ
  have hφu : ∀ l, φ (u l) = 0 := by intro l; simp [φ, hu]
  have hW : ∀ K : Fin m → Fin (p ^ N), φ (coeff J (taylorMonomial u N K)) = if J = exponentOfFin N K then 1 else 0 := by
    intro K
    rw [← coeff_map]
    have : map φ (taylorMonomial u N K) = monomial (exponentOfFin N K) (1 : P) := by
      simp only [taylorMonomial, map_prod, map_pow, map_add, map_C, map_X, hφu, map_zero, zero_add]
      rw [prod_X_pow_eq_monomial]; rfl
    rw [this, coeff_monomial]
  have h1 : constantCoeff (taylorCoeff hO u N f J : MvPowerSeries (Fin m) P) = φ (taylorCoeff hO u N f J) := rfl
  rw [h1]
  simp only [taylorCoeff, map_sum, map_mul, map_pow, hW]
  set KJ : Fin m → Fin (p ^ N) := fun l => ⟨J l, hJ l⟩ with hKJdef
  have hKJ : exponentOfFin N KJ = J := by ext l; simp [exponentOfFin, KJ]
  rw [Finset.sum_eq_single KJ]
  · rw [if_pos hKJ.symm, one_mul]
    show (constantCoeff (iterFrobeniusRootComponent N (f : MvPowerSeries (Fin m) P) KJ)) ^ p ^ N = _
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_iterFrobeniusRootComponent, smul_zero, add_zero, iterateFrobeniusEquiv_symm_pow, hKJ]
  · intro K _ hK
    rw [if_neg, zero_mul]
    intro h; apply hK
    funext l; apply Fin.ext
    have := congrArg (fun F => F l) h
    simp [exponentOfFin, KJ] at this ⊢; omega
  · simp

omit hu in
def CoeffsIntegral (W : MvPowerSeries (Fin m) O) : Prop :=
  ∀ J, CoeffNormLe 1 (((coeff J W : O)) : MvPowerSeries (Fin m) P)

omit hu in
lemma coeffsIntegral_mul {A B : MvPowerSeries (Fin m) O} (hA : CoeffsIntegral A) (hB : CoeffsIntegral B) : CoeffsIntegral (A * B) := by
  intro J
  rw [coeff_mul, AddSubmonoidClass.coe_finsetSum]
  refine coeffNormLe_sum _ zero_le_one _ fun q _ => ?_
  rw [MulMemClass.coe_mul]
  simpa using (hA q.1).mul zero_le_one zero_le_one (hB q.2)

omit hu in
lemma coeffsIntegral_one : CoeffsIntegral (1 : MvPowerSeries (Fin m) O) := by
  classical
  intro J
  rw [coeff_one]
  split_ifs
  · simpa using (coeffNormLe_one : CoeffNormLe 1 (1 : MvPowerSeries (Fin m) P))
  · simpa using coeffNormLe_zero (σ := Fin m) (P := P) zero_le_one

omit hu in
lemma coeffsIntegral_pow {A : MvPowerSeries (Fin m) O} (hA : CoeffsIntegral A) (n : ℕ) : CoeffsIntegral (A ^ n) := by
  induction n with
  | zero => simpa using coeffsIntegral_one
  | succ n ih => rw [pow_succ]; exact coeffsIntegral_mul ih hA

omit hu in
lemma coeffsIntegral_prod {ι : Type*} (s : Finset ι) (A : ι → MvPowerSeries (Fin m) O) (h : ∀ i ∈ s, CoeffsIntegral (A i)) :
    CoeffsIntegral (∏ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffsIntegral_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact coeffsIntegral_mul (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma coeffsIntegral_C_add_X (l : Fin m) : CoeffsIntegral (C (u l) + X l : MvPowerSeries (Fin m) O) := by
  classical
  intro J
  rw [map_add, coeff_C, coeff_X, AddMemClass.coe_add]
  refine CoeffNormLe.add ?_ ?_
  · split_ifs
    · rw [hu]; intro I; rw [coeff_X]; split_ifs <;> simp
    · simpa using coeffNormLe_zero (σ := Fin m) (P := P) zero_le_one
  · split_ifs
    · simpa using (coeffNormLe_one : CoeffNormLe 1 (1 : MvPowerSeries (Fin m) P))
    · simpa using coeffNormLe_zero (σ := Fin m) (P := P) zero_le_one

theorem coeffNormLe_taylorCoeff (N : ℕ) (f : O) (hf : CoeffNormLe 1 (f : MvPowerSeries (Fin m) P)) (J : Fin m →₀ ℕ) :
    CoeffNormLe 1 (taylorCoeff hO u N f J : MvPowerSeries (Fin m) P) := by
  rw [taylorCoeff, AddSubmonoidClass.coe_finsetSum]
  refine coeffNormLe_sum _ zero_le_one _ fun K _ => ?_
  rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow]
  have hW : CoeffsIntegral (taylorMonomial u N K) := coeffsIntegral_prod _ _ fun l _ => coeffsIntegral_pow (coeffsIntegral_C_add_X hu l) _
  simpa [iterFrobeniusRootComponentBounded] using (hW J).mul zero_le_one zero_le_one ((coeffNormLe_iterFrobeniusRootComponent hf N K).pow _)

end

end Desingularization.LogResolution.FiberSystems.IntegralCoefficientBounds
