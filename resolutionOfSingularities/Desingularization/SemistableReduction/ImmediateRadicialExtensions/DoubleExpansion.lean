import Desingularization.SemistableReduction.ImmediateRadicialExtensions.MvWeightedCoeffBounded
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.NewtonMaps

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem optionElim_apply_none_some {σ : Type*} (x : Option σ →₀ ℕ) :
    Finsupp.optionElim (x none) x.some = x := by
  ext o; cases o <;> simp

theorem coeff_optionEquivLeft_symm {σ : Type*} (p : PowerSeries (MvPowerSeries σ K)) (x : Option σ →₀ ℕ) :
    coeff x ((optionEquivLeft σ K).symm p) = coeff x.some (PowerSeries.coeff (x none) p) := by
  have := coeff_coeff_optionEquivLeft ((optionEquivLeft σ K).symm p) (x none) x.some
  rw [AlgEquiv.apply_symm_apply, optionElim_apply_none_some] at this
  exact this.symm

theorem coeff_eq_powerSeries_coeff (f : PowerSeries K) (y : Unit →₀ ℕ) :
    coeff y f = PowerSeries.coeff (y ()) f := by
  have : y = Finsupp.single () (y ()) := by ext; simp
  rw [this]; simp [PowerSeries.coeff]

noncomputable def doubleExpansionRingHom (θ : K →ₐ[k] PowerSeries K) : K →+* MvPowerSeries (Option Unit) K :=
  (optionEquivLeft Unit K).symm.toRingEquiv.toRingHom.comp
    ((PowerSeries.map θ.toRingHom).comp θ.toRingHom)

theorem coeff_doubleExpansionRingHom (θ : K →ₐ[k] PowerSeries K) (g : K) (x : Option Unit →₀ ℕ) :
    coeff x (doubleExpansionRingHom θ g) =
      PowerSeries.coeff (x (some ())) (θ (PowerSeries.coeff (x none) (θ g))) := by
  simp only [doubleExpansionRingHom, RingHom.comp_apply]
  erw [coeff_optionEquivLeft_symm]
  rw [PowerSeries.coeff_map, coeff_eq_powerSeries_coeff]
  rfl

noncomputable def taylorExpansionRingHom {n : ℕ} (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K) :
    K →+* MvPowerSeries (Option (Fin n)) K :=
  (optionEquivLeft (Fin n) K).symm.toRingEquiv.toRingHom.comp
    ((PowerSeries.map T.toRingHom).comp θ.toRingHom)

theorem coeff_taylorExpansionRingHom {n : ℕ} (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K) (g : K)
    (x : Option (Fin n) →₀ ℕ) :
    coeff x (taylorExpansionRingHom θ T g) = coeff x.some (T (PowerSeries.coeff (x none) (θ g))) := by
  simp only [taylorExpansionRingHom, RingHom.comp_apply]
  erw [coeff_optionEquivLeft_symm]

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ}

noncomputable def sumVariables : MvPowerSeries (Option Unit) K := X none + X (some ())

theorem eq_single_none_add_single_some (e : Option Unit →₀ ℕ) :
    e = Finsupp.single none (e none) + Finsupp.single (some ()) (e (some ())) := by
  ext o; rcases o with _ | ⟨⟨⟩⟩ <;> simp

theorem coeff_sumVariables_pow (N : ℕ) (e : Option Unit →₀ ℕ) :
    coeff e ((sumVariables : MvPowerSeries (Option Unit) K) ^ N) =
      if e none + e (some ()) = N then (N.choose (e none) : K) else 0 := by
  rw [sumVariables, add_pow, map_sum]
  simp only [X_pow_eq, monomial_mul_monomial, mul_one]
  have hm : ∀ m ∈ Finset.range (N + 1), coeff e (monomial (Finsupp.single none m +
      Finsupp.single (some ()) (N - m)) (1 : K) * ((N.choose m : ℕ) : MvPowerSeries (Option Unit) K)) =
      if e none = m ∧ e (some ()) = N - m then (N.choose m : K) else 0 := by
    intro m _
    rw [← map_natCast (C (σ := Option Unit) (R := K)), mul_comm, coeff_C_mul, coeff_monomial]
    have : (e = Finsupp.single none m + Finsupp.single (some ()) (N - m)) ↔
        (e none = m ∧ e (some ()) = N - m) := by
      constructor
      · rintro rfl; simp
      · rintro ⟨h1, h2⟩; rw [eq_single_none_add_single_some e, h1, h2]
    by_cases h : e none = m ∧ e (some ()) = N - m
    · rw [if_pos (this.2 h), if_pos h, mul_one]
    · rw [if_neg (fun h' => h (this.1 h')), if_neg h, mul_zero]
  rw [Finset.sum_congr rfl hm]
  by_cases hN : e none + e (some ()) = N
  · rw [if_pos hN, Finset.sum_eq_single (e none)]
    · rw [if_pos ⟨rfl, by omega⟩]
    · intro b _ hb; rw [if_neg (fun h => hb h.1.symm)]
    · intro h; exfalso; exact h (Finset.mem_range.2 (by omega))
  · rw [if_neg hN]
    exact Finset.sum_eq_zero (fun m hm => by
      rw [if_neg]; rintro ⟨h1, h2⟩
      have := Finset.mem_range.1 hm; omega)

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ}

noncomputable def substSumAndPerturbation (ε : Fin n → MvPowerSeries (Option Unit) K) :
    Option (Fin n) → MvPowerSeries (Option Unit) K := fun o => Option.elim o sumVariables ε

theorem hasSubst_substSumAndPerturbation {ε : Fin n → MvPowerSeries (Option Unit) K}
    (hε : ∀ i, constantCoeff (ε i) = 0) : HasSubst (substSumAndPerturbation ε) :=
  hasSubst_of_constantCoeff_zero (fun o => by cases o <;> simp [substSumAndPerturbation, sumVariables, hε])

noncomputable def taylorSubst (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    (ε : Fin n → MvPowerSeries (Option Unit) K) (g : K) : MvPowerSeries (Option Unit) K :=
  subst (substSumAndPerturbation ε) (taylorExpansionRingHom θ T g)

theorem prod_pow_substSumAndPerturbation_eq_sumVariables_pow (ε : Fin n → MvPowerSeries (Option Unit) K) (D : Option (Fin n) →₀ ℕ)
    (hD : ∀ i, D (some i) = 0) : (D.prod fun o e => substSumAndPerturbation ε o ^ e) = sumVariables ^ (D none) := by
  classical
  have : D = Finsupp.single none (D none) := by
    ext o; cases o <;> simp [hD]
  rw [this, Finsupp.prod_single_index (by simp)]
  simp [substSumAndPerturbation]

theorem prod_pow_substSumAndPerturbation_zero_eq_zero (D : Option (Fin n) →₀ ℕ) (i : Fin n) (hi : D (some i) ≠ 0) :
    (D.prod fun o e => substSumAndPerturbation (fun _ => (0 : MvPowerSeries (Option Unit) K)) o ^ e) = 0 := by
  classical
  rw [finsupp_prod_pow_eq_prod_support]
  exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hi) (by simp [substSumAndPerturbation, zero_pow hi])

theorem coeff_taylorSubst_zero_eq_choose_mul (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    (hTc : ∀ x, constantCoeff (T x) = x) (g : K) (e : Option Unit →₀ ℕ) :
    coeff e (taylorSubst θ T (fun _ => 0) g) = ((e none + e (some ())).choose (e none) : K) *
      PowerSeries.coeff (e none + e (some ())) (θ g) := by
  classical
  set N := e none + e (some ())
  rw [taylorSubst, coeff_subst (hasSubst_substSumAndPerturbation (by simp)), finsum_eq_single _ (Finsupp.single none N)]
  · rw [prod_pow_substSumAndPerturbation_eq_sumVariables_pow _ _ (by simp), coeff_sumVariables_pow, Finsupp.single_eq_same, if_pos rfl,
      coeff_taylorExpansionRingHom, smul_eq_mul]
    simp [hTc, mul_comm, N]
  · intro D hD
    by_cases h : ∀ i, D (some i) = 0
    · rw [prod_pow_substSumAndPerturbation_eq_sumVariables_pow _ _ h, coeff_sumVariables_pow, if_neg, smul_zero]
      intro hN; apply hD
      ext o; cases o <;> simp [h, hN, N]
    · push Not at h
      obtain ⟨i, hi⟩ := h
      rw [prod_pow_substSumAndPerturbation_zero_eq_zero D i hi]; simp

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ}

def nonconstantInXPart (F : MvPowerSeries (Option (Fin n)) K) : MvPowerSeries (Option (Fin n)) K :=
  fun D => if ∀ i, D (some i) = 0 then 0 else F D

theorem coeff_nonconstantInXPart (F : MvPowerSeries (Option (Fin n)) K) (D : Option (Fin n) →₀ ℕ) :
    coeff D (nonconstantInXPart F) = if ∀ i, D (some i) = 0 then 0 else coeff D F := rfl

theorem subst_sub_subst_zero_eq_subst_nonconstantInXPart {ε : Fin n → MvPowerSeries (Option Unit) K}
    (hε : ∀ i, constantCoeff (ε i) = 0) (F : MvPowerSeries (Option (Fin n)) K) :
    subst (substSumAndPerturbation ε) F - subst (substSumAndPerturbation (fun _ => 0)) F = subst (substSumAndPerturbation ε) (nonconstantInXPart F) := by
  classical
  have h1 := hasSubst_substSumAndPerturbation hε
  have h0 := hasSubst_substSumAndPerturbation (K := K) (n := n) (ε := fun _ => 0) (by simp)
  ext e
  rw [map_sub, coeff_subst h1, coeff_subst h0, coeff_subst h1,
    ← finsum_sub_distrib (coeff_subst_finite h1 F e) (coeff_subst_finite h0 F e)]
  refine finsum_congr (fun D => ?_)
  rw [coeff_nonconstantInXPart]
  by_cases h : ∀ i, D (some i) = 0
  · rw [if_pos h, prod_pow_substSumAndPerturbation_eq_sumVariables_pow _ _ h, prod_pow_substSumAndPerturbation_eq_sumVariables_pow _ _ h]; simp
  · rw [if_neg h]
    push Not at h
    obtain ⟨i, hi⟩ := h
    rw [prod_pow_substSumAndPerturbation_zero_eq_zero D i hi]; simp

noncomputable def variableWeights (ρ x : ℝ≥0) (τv : Fin n → ℝ≥0) : Option (Fin n) → ℝ≥0 :=
  fun o => Option.elim o ρ (fun i => x * τv i)

theorem monomialWeight_variableWeights (ρ x : ℝ≥0) (τv : Fin n → ℝ≥0) (D : Option (Fin n) →₀ ℕ) :
    monomialWeight (variableWeights ρ x τv) D = ρ ^ D none * (x ^ D.some.degree * ∏ i, τv i ^ D (some i)) := by
  classical
  rw [monomialWeight, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_option]
  simp only [variableWeights, Option.elim, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finsupp.degree_eq_sum, Finsupp.some_apply]

theorem mvWeightedCoeff_nonconstantInXPart_taylorExpansion_le {v : Valuation K ℝ≥0} (θ : K →ₐ[k] PowerSeries K)
    (T : K →ₐ[k] MvPowerSeries (Fin n) K) {τ : Fin n → K} {c x ρ B : ℝ≥0}
    (hTay : ∀ g (I : Fin n →₀ ℕ), v (coeff I (T g)) * ∏ i, v (τ i) ^ I i ≤
      c ^ (2 * I.degree) * v g) (hcx : c ^ 2 * x ≤ 1) (g : K)
    (hg : ∀ m, weightedCoeff v ρ (θ g) m ≤ B) (D : Option (Fin n) →₀ ℕ) :
    mvWeightedCoeff v (variableWeights ρ x (fun i => v (τ i))) (nonconstantInXPart (taylorExpansionRingHom θ T g)) D ≤ c ^ 2 * x * B := by
  rw [mvWeightedCoeff, coeff_nonconstantInXPart]
  split_ifs with h
  · simp
  have hI : 1 ≤ D.some.degree := by
    push Not at h; obtain ⟨i, hi⟩ := h
    rw [Finsupp.degree_eq_sum]
    exact le_trans (Nat.one_le_iff_ne_zero.2 (by simpa using hi))
      (Finset.single_le_sum (f := fun j => D.some j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  rw [coeff_taylorExpansionRingHom, monomialWeight_variableWeights]
  have hT := hTay (PowerSeries.coeff (D none) (θ g)) D.some
  simp only [Finsupp.some_apply] at hT
  have hB := hg (D none)
  rw [weightedCoeff] at hB
  set d := D.some.degree
  calc v (coeff D.some (T (PowerSeries.coeff (D none) (θ g)))) *
        (ρ ^ D none * (x ^ d * ∏ i, v (τ i) ^ D (some i)))
      = (v (coeff D.some (T (PowerSeries.coeff (D none) (θ g)))) * ∏ i, v (τ i) ^ D (some i)) *
          (x ^ d * ρ ^ D none) := by ring
    _ ≤ (c ^ (2 * d) * v (PowerSeries.coeff (D none) (θ g))) * (x ^ d * ρ ^ D none) :=
        mul_le_mul_of_nonneg_right hT zero_le
    _ = (c ^ 2 * x) ^ d * (v (PowerSeries.coeff (D none) (θ g)) * ρ ^ D none) := by
        rw [pow_mul, mul_pow]; ring
    _ ≤ (c ^ 2 * x) ^ 1 * B := by
        refine mul_le_mul (pow_le_pow_of_le_one zero_le hcx hI) hB zero_le zero_le
    _ = c ^ 2 * x * B := by rw [pow_one]

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.NewtonMaps
