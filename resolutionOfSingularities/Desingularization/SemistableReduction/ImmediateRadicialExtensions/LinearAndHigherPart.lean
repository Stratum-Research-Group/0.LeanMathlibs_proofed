import Desingularization.SemistableReduction.ImmediateRadicialExtensions.TaylorSubstAlgHom
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.NewtonMaps

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ} {v : Valuation K ℝ≥0}

theorem hasSubst_sumVariables : HasSubst (fun _ : Unit => (sumVariables : MvPowerSeries (Option Unit) K)) :=
  hasSubst_of_constantCoeff_zero (fun _ => by simp [sumVariables])

theorem hasSubst_X_none : HasSubst (fun _ : Unit => (X none : MvPowerSeries (Option (Fin n)) K)) :=
  hasSubst_of_constantCoeff_zero (fun _ => by simp)

noncomputable def substSum (f : PowerSeries K) : MvPowerSeries (Option Unit) K :=
  subst (fun _ : Unit => (sumVariables : MvPowerSeries (Option Unit) K)) f

noncomputable def substFirstVariable (f : PowerSeries K) : MvPowerSeries (Option (Fin n)) K :=
  subst (fun _ : Unit => (X none : MvPowerSeries (Option (Fin n)) K)) f

theorem substSum_mul (f g : PowerSeries K) : substSum (f * g) = substSum f * substSum g := subst_mul hasSubst_sumVariables f g

theorem substSum_one : substSum (1 : PowerSeries K) = 1 := by
  rw [substSum, ← coe_substAlgHom hasSubst_sumVariables, map_one]

theorem substSum_zero : substSum (0 : PowerSeries K) = 0 := by
  rw [substSum, ← coe_substAlgHom hasSubst_sumVariables, map_zero]

noncomputable def substSumRingHom : PowerSeries K →+* MvPowerSeries (Option Unit) K :=
  (substAlgHom (hasSubst_sumVariables (K := K))).toRingHom

theorem substSumRingHom_apply (f : PowerSeries K) : substSumRingHom f = substSum f := by
  show substAlgHom hasSubst_sumVariables f = _
  rw [coe_substAlgHom]
  rfl

theorem subst_substFirstVariable {ε : Fin n → MvPowerSeries (Option Unit) K} (hε0 : ∀ i, constantCoeff (ε i) = 0)
    (f : PowerSeries K) : subst (substSumAndPerturbation ε) (substFirstVariable f) = substSum f := by
  rw [substFirstVariable, subst_comp_subst_apply hasSubst_X_none (hasSubst_substSumAndPerturbation hε0), substSum]
  congr 1
  funext _
  rw [subst_X (hasSubst_substSumAndPerturbation hε0)]
  rfl

theorem coeff_substFirstVariable (f : PowerSeries K) (D : Option (Fin n) →₀ ℕ) :
    coeff D (substFirstVariable f : MvPowerSeries (Option (Fin n)) K) =
      if D.some = 0 then PowerSeries.coeff (D none) f else 0 := by
  classical
  rw [substFirstVariable, coeff_subst hasSubst_X_none, finsum_eq_single _ (Finsupp.single () (D none))]
  · rw [Finsupp.prod_single_index (by simp), X_pow_eq, coeff_monomial, smul_eq_mul, coeff_eq_powerSeries_coeff]
    simp only [Finsupp.single_eq_same]
    by_cases h : D.some = 0
    · rw [if_pos, if_pos h, mul_one]
      rw [← optionElim_apply_none_some D, h]
      ext o
      cases o <;> simp
    · rw [if_neg, if_neg h, mul_zero]
      intro hD
      apply h
      rw [hD]
      ext
      simp
  · intro D' hD'
    rw [smul_eq_mul]
    have : D' = Finsupp.single () (D' ()) := by ext; simp
    rw [this, Finsupp.prod_single_index (by simp), X_pow_eq, coeff_monomial, if_neg, mul_zero]
    rintro rfl
    apply hD'
    rw [this]
    simp

theorem mvWeightedCoeffBounded_substSum {ρ B : ℝ≥0} {f : PowerSeries K} (hf : ∀ m, weightedCoeff v ρ f m ≤ B) (d : ℕ) :
    MvWeightedCoeffBounded v (fun _ => ρ) (substSum f) B d := by
  refine mvWeightedCoeffBounded_subst _ hasSubst_sumVariables (fun _ => ?_) (fun _ => ρ) (fun _ => mvWeightedCoeffBounded_sumVariables ρ d) f B (fun D _ => ?_)
  · intro e he
    have : e = 0 := (Finsupp.degree_eq_zero_iff e).1 (by omega)
    subst this
    simp [sumVariables]
  · rw [mvWeightedCoeff, monomialWeight_const, coeff_eq_powerSeries_coeff]
    have : D.degree = D () := by rw [Finsupp.degree_eq_sum]; simp
    rw [this]
    exact hf _

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ} {v : Valuation K ℝ≥0}

noncomputable def linearPart (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    (τ : Fin n → K) (i : Fin n) : MvPowerSeries (Option (Fin n)) K :=
  ∑ j, substFirstVariable (coeffwiseDerivative T j (θ (τ i))) * X (some j)

theorem finsupp_some_eq_zero_iff (F : Option (Fin n) →₀ ℕ) : F.some = 0 ↔ ∀ i, F (some i) = 0 := by
  constructor
  · intro h i
    have := congrArg (fun G => G i) h
    simpa using this
  · intro h
    ext i
    simp [h]

theorem exists_eq_single_of_degree_eq_one (F : Fin n →₀ ℕ) (h : F.degree = 1) : ∃ j, F = Finsupp.single j 1 := by
  classical
  rw [Finsupp.degree_eq_sum] at h
  have hne : ∃ j, F j ≠ 0 := by
    by_contra hc
    push Not at hc
    simp [hc] at h
  obtain ⟨j, hj⟩ := hne
  have hsplit := Finset.add_sum_erase Finset.univ (fun i => F i) (Finset.mem_univ j)
  rw [h] at hsplit
  have hj1 : F j = 1 := by omega
  have hrest : ∀ i ∈ Finset.univ.erase j, F i = 0 :=
    Finset.sum_eq_zero_iff.1 (by omega)
  refine ⟨j, ?_⟩
  ext i
  by_cases hij : i = j
  · subst hij
    simp [hj1]
  · rw [Finsupp.single_apply, if_neg (Ne.symm hij)]
    exact hrest i (Finset.mem_erase.2 ⟨hij, Finset.mem_univ _⟩)

theorem coeff_substFirstVariable_mul_X (f : PowerSeries K) (j : Fin n) (D : Option (Fin n) →₀ ℕ) :
    coeff D (substFirstVariable f * X (some j) : MvPowerSeries (Option (Fin n)) K) =
      if 1 ≤ D (some j) ∧ ∀ i, i ≠ j → D (some i) = 0 then
        (if D (some j) = 1 then PowerSeries.coeff (D none) f else 0) else 0 := by
  classical
  rw [X, coeff_mul_monomial, mul_one]
  by_cases h1 : 1 ≤ D (some j)
  · rw [if_pos (Finsupp.single_le_iff.2 h1), coeff_substFirstVariable]
    have hs : ((D - Finsupp.single (some j) 1).some = 0) ↔
        (D (some j) = 1 ∧ ∀ i, i ≠ j → D (some i) = 0) := by
      rw [finsupp_some_eq_zero_iff]
      constructor
      · intro h
        refine ⟨?_, fun i hi => ?_⟩
        · have := h j
          simp at this
          omega
        · have := h i
          simpa [Finsupp.single_apply, hi, Ne.symm hi] using this
      · rintro ⟨ha, hb⟩ i
        by_cases hij : i = j
        · subst hij
          simp [ha]
        · simp [Finsupp.single_apply, hij, Ne.symm hij, hb i hij]
    by_cases h2 : D (some j) = 1 ∧ ∀ i, i ≠ j → D (some i) = 0
    · rw [if_pos (hs.2 h2), if_pos ⟨h1, h2.2⟩, if_pos h2.1]
      simp
    · rw [if_neg (fun h => h2 (hs.1 h))]
      by_cases h3 : ∀ i, i ≠ j → D (some i) = 0
      · rw [if_pos ⟨h1, h3⟩, if_neg (fun h => h2 ⟨h, h3⟩)]
      · rw [if_neg (fun h => h3 h.2)]
  · rw [if_neg (fun h => h1 (Finsupp.single_le_iff.1 h)), if_neg (fun h => h1 h.1)]

theorem coeff_linearPart_of_eq_single (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    (τ : Fin n → K) (i j : Fin n) (D : Option (Fin n) →₀ ℕ) (hD : D.some = Finsupp.single j 1) :
    coeff D (linearPart θ T τ i) = PowerSeries.coeff (D none) (coeffwiseDerivative T j (θ (τ i))) := by
  classical
  have hD' : ∀ i', D (some i') = if i' = j then 1 else 0 := by
    intro i'
    have := congrArg (fun G => G i') hD
    simp only [Finsupp.some_apply] at this
    rw [this, Finsupp.single_apply]
    by_cases h : i' = j
    · subst h
      simp
    · rw [if_neg (Ne.symm h), if_neg h]
  rw [linearPart, map_sum, Finset.sum_eq_single j]
  · rw [coeff_substFirstVariable_mul_X, if_pos ⟨by simp [hD'], fun i' hi' => by simp [hD', hi']⟩,
      if_pos (by simp [hD'])]
  · intro j' _ hj'
    rw [coeff_substFirstVariable_mul_X, if_neg]
    intro h
    have := h.1
    rw [hD' j', if_neg hj'] at this
    omega
  · simp

theorem coeff_linearPart_of_degree_ne_one (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    (τ : Fin n → K) (i : Fin n) (D : Option (Fin n) →₀ ℕ) (hD : D.some.degree ≠ 1) :
    coeff D (linearPart θ T τ i) = 0 := by
  classical
  rw [linearPart, map_sum]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  rw [coeff_substFirstVariable_mul_X]
  split_ifs with h1 h2
  · exfalso
    apply hD
    have : D.some = Finsupp.single j 1 := by
      ext i'
      by_cases hij : i' = j
      · subst hij
        simp [h2]
      · simp [Finsupp.single_apply, hij, Ne.symm hij, h1.2 i' hij]
    rw [this]
    simp
  · rfl
  · rfl

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ} {v : Valuation K ℝ≥0}

noncomputable def higherPart (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    (τ : Fin n → K) (i : Fin n) : MvPowerSeries (Option (Fin n)) K :=
  nonconstantInXPart (taylorExpansionRingHom θ T (τ i)) - linearPart θ T τ i

theorem coeff_higherPart_of_degree_le_one (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    (τ : Fin n → K) (i : Fin n) (D : Option (Fin n) →₀ ℕ) (hD : D.some.degree ≤ 1) :
    coeff D (higherPart θ T τ i) = 0 := by
  rw [higherPart, map_sub, coeff_nonconstantInXPart]
  rcases Nat.lt_or_ge D.some.degree 1 with h0 | h1
  · have hz : D.some = 0 := (Finsupp.degree_eq_zero_iff _).1 (by omega)
    rw [if_pos ((finsupp_some_eq_zero_iff D).1 hz), coeff_linearPart_of_degree_ne_one θ T τ i D (by omega), sub_zero]
  · obtain ⟨j, hj⟩ := exists_eq_single_of_degree_eq_one D.some (by omega)
    rw [if_neg, coeff_linearPart_of_eq_single θ T τ i j D hj, coeff_taylorExpansionRingHom, hj, coeff_coeffwiseDerivative]
    · exact sub_self _
    · intro h
      have := (finsupp_some_eq_zero_iff D).2 h
      rw [hj] at this
      simp at this

theorem mvWeightedCoeff_higherPart_le (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    {τ : Fin n → K} {c x ρ : ℝ≥0}
    (hTay : ∀ g (I : Fin n →₀ ℕ), v (coeff I (T g)) * ∏ i, v (τ i) ^ I i ≤
      c ^ (2 * I.degree) * v g) (hcx : c ^ 2 * x ≤ 1) (i : Fin n)
    (hτb : ∀ m, weightedCoeff v ρ (θ (τ i)) m ≤ v (τ i)) (D : Option (Fin n) →₀ ℕ) :
    mvWeightedCoeff v (variableWeights ρ x (fun i => v (τ i))) (higherPart θ T τ i) D ≤ (c ^ 2 * x) ^ 2 * v (τ i) := by
  by_cases hD : D.some.degree ≤ 1
  · rw [mvWeightedCoeff, coeff_higherPart_of_degree_le_one θ T τ i D hD]
    simp
  push Not at hD
  rw [mvWeightedCoeff, higherPart, map_sub, coeff_linearPart_of_degree_ne_one θ T τ i D (by omega), sub_zero, coeff_nonconstantInXPart, if_neg]
  swap
  · intro h
    have := (finsupp_some_eq_zero_iff D).2 h
    rw [this] at hD
    simp at hD
  rw [coeff_taylorExpansionRingHom, monomialWeight_variableWeights]
  have hT := hTay (PowerSeries.coeff (D none) (θ (τ i))) D.some
  simp only [Finsupp.some_apply] at hT
  have hB := hτb (D none)
  rw [weightedCoeff] at hB
  set d := D.some.degree
  calc v (coeff D.some (T (PowerSeries.coeff (D none) (θ (τ i))))) *
        (ρ ^ D none * (x ^ d * ∏ i, v (τ i) ^ D (some i)))
      = (v (coeff D.some (T (PowerSeries.coeff (D none) (θ (τ i))))) * ∏ i, v (τ i) ^ D (some i)) *
          (x ^ d * ρ ^ D none) := by ring
    _ ≤ (c ^ (2 * d) * v (PowerSeries.coeff (D none) (θ (τ i)))) * (x ^ d * ρ ^ D none) :=
        mul_le_mul_of_nonneg_right hT zero_le
    _ = (c ^ 2 * x) ^ d * (v (PowerSeries.coeff (D none) (θ (τ i))) * ρ ^ D none) := by
        rw [pow_mul, mul_pow]; ring
    _ ≤ (c ^ 2 * x) ^ 2 * v (τ i) :=
        mul_le_mul (pow_le_pow_of_le_one zero_le hcx (by omega)) hB zero_le zero_le

noncomputable def higherPartSubst (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    (τ : Fin n → K) (ε : Fin n → MvPowerSeries (Option Unit) K) (i : Fin n) :
    MvPowerSeries (Option Unit) K := subst (substSumAndPerturbation ε) (higherPart θ T τ i)

theorem taylorSubst_eq_add_linear_add_higherPartSubst (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    (τ : Fin n → K) {ε : Fin n → MvPowerSeries (Option Unit) K}
    (hε0 : ∀ i, constantCoeff (ε i) = 0) (i : Fin n) :
    taylorSubst θ T ε (τ i) = taylorSubst θ T (fun _ => 0) (τ i) +
      ∑ j, substSum (coeffwiseDerivative T j (θ (τ i))) * ε j + higherPartSubst θ T τ ε i := by
  have h1 := subst_sub_subst_zero_eq_subst_nonconstantInXPart hε0 (taylorExpansionRingHom θ T (τ i))
  have h2 : nonconstantInXPart (taylorExpansionRingHom θ T (τ i)) = linearPart θ T τ i + higherPart θ T τ i := by rw [higherPart]; ring
  have h3 : subst (substSumAndPerturbation ε) (linearPart θ T τ i) = ∑ j, substSum (coeffwiseDerivative T j (θ (τ i))) * ε j := by
    rw [linearPart, ← coe_substAlgHom (hasSubst_substSumAndPerturbation hε0), map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_mul, coe_substAlgHom, subst_substFirstVariable hε0, subst_X (hasSubst_substSumAndPerturbation hε0)]
    rfl
  have h4 : subst (substSumAndPerturbation ε) (nonconstantInXPart (taylorExpansionRingHom θ T (τ i))) =
      subst (substSumAndPerturbation ε) (linearPart θ T τ i) + subst (substSumAndPerturbation ε) (higherPart θ T τ i) := by
    rw [h2, subst_add (hasSubst_substSumAndPerturbation hε0)]
  rw [taylorSubst, taylorSubst, higherPartSubst, ← h3, add_assoc, ← h4, ← h1]
  ring

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.NewtonMaps
