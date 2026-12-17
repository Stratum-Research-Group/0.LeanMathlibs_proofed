import Desingularization.SemistableReduction.ChartsOfValuations.ScaledRootDescentHasseExpansion
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts
open Desingularization.SemistableReduction.LocalMonomialization

namespace DescentOfAdjoinedRoot
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem exists_isDescentOfAdjoin_of_root_near (hD : DescendChart k Ω w) {K K' : IntermediateField k Ω} {A : Subalgebra k Ω}
    {f : Polynomial Ω} {τ c' : Ω} (hKK' : K ≤ K') (hAK : A ≤ K.toSubalgebra) (hfA : ∀ i, f.coeff i ∈ A)
    (hτA : τ ∈ A) (hfc' : f.eval c' = 0) (C' : MonomialChart w K') (hC' : C'.HasMonomialDenominatorsOver (A ⊔ Algebra.adjoin k {c'}))
    (hmono : C'.IsMonomial ((derivative f).eval c'))
    (hsmall : ∀ i, 2 ≤ i → C'.IsMultipleOfFullMonomial ((τ - c') ^ (i - 1) * (hasseDeriv i f).eval c' / (derivative f).eval c') ∧
      w ((τ - c') ^ (i - 1) * (hasseDeriv i f).eval c' / (derivative f).eval c') < 1)
    (hmin : C'.MinimalDegreeOrNormalDenominators K A f.natDegree c') (hd0 : τ - c' ≠ 0) :
    ∃ (C : MonomialChart w K) (Z : Ω), C.IsDescentOfAdjoin C' A Z := by
  have hAR : A ≤ C'.R := le_sup_left.trans hC'.1
  have hu0 : (derivative f).eval c' ≠ 0 := hmono.ne_zero
  obtain ⟨n, hn⟩ : ∃ n, f.natDegree = n + 1 := by
    refine ⟨f.natDegree - 1, ?_⟩
    rcases Nat.eq_zero_or_pos f.natDegree with h | h
    · exfalso; apply hu0; rw [eq_C_of_natDegree_eq_zero h]; simp
    · omega
  obtain ⟨σ, hσ, hT⟩ := exists_pow_mul_hasseDeriv_eval_eq_mul_choose_add C' f τ c' n hn hfc' hu0 hsmall
  have hexp := eval_eq_sum_hasseDeriv_eval_mul_sub_pow f τ c'
  rw [hfc', hn] at hexp
  obtain ⟨d, hd⟩ : ∃ d, d = τ - c' := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = (derivative f).eval c' := ⟨_, rfl⟩
  obtain ⟨F, hFd⟩ : ∃ F, F = f.eval τ := ⟨_, rfl⟩
  obtain ⟨F1, hF1d⟩ : ∃ F1, F1 = (derivative f).eval τ := ⟨_, rfl⟩
  obtain ⟨e1, he1d⟩ : ∃ e, e = 1 + σ 1 := ⟨_, rfl⟩
  obtain ⟨e2, he2d⟩ : ∃ e, e = 1 + σ 0 := ⟨_, rfl⟩
  rw [← hd] at hT hd0 hsmall
  rw [← hu] at hT hu0 hmono
  have hc'τ : c' - τ = -d := by rw [hd]; ring
  rw [hc'τ] at hexp
  have he1R : e1 ∈ C'.R := he1d ▸ add_mem C'.R.one_mem (hσ 1).1.mem_localRing
  have he2R : e2 ∈ C'.R := he2d ▸ add_mem C'.R.one_mem (hσ 0).1.mem_localRing
  have he1 : w e1 = 1 := he1d ▸ w.map_one_add_of_lt (hσ 1).2
  have he2 : w e2 = 1 := he2d ▸ w.map_one_add_of_lt (hσ 0).2
  have he10 : e1 ≠ 0 := by rintro rfl; simp at he1
  have he20 : e2 ≠ 0 := by rintro rfl; simp at he2
  have hF : F = d * u * e2 := by
    have h := hT 0
    rwa [pow_zero, one_mul, hasseDeriv_zero', Nat.choose_zero_right, Nat.cast_one, ← hFd, ← he2d] at h
  have hF1 : F1 = u * e1 := by
    have h := hT 1
    rw [pow_one, hasseDeriv_one', Nat.choose_self, Nat.cast_one, ← hF1d, ← he1d] at h
    exact mul_left_cancel₀ hd0 (h.trans (by ring))
  have hF0 : F ≠ 0 := by rw [hF]; exact mul_ne_zero (mul_ne_zero hd0 hu0) he20
  have hF10 : F1 ≠ 0 := by rw [hF1]; exact mul_ne_zero hu0 he10
  have hDiA : ∀ i, (hasseDeriv i f).eval τ ∈ A := fun i =>
    Desingularization.SemistableReduction.LocalMonomialization.eval_mem (fun j => by rw [hasseDeriv_coeff]; exact mul_mem (A.natCast_mem _) (hfA _)) hτA
  have hFA : F ∈ A := hFd ▸ Desingularization.SemistableReduction.LocalMonomialization.eval_mem hfA hτA
  have hF1A : F1 ∈ A := hF1d ▸ Desingularization.SemistableReduction.LocalMonomialization.eval_mem (fun j => by
    rw [coeff_derivative]; exact mul_mem (hfA _) (add_mem (A.natCast_mem j) A.one_mem)) hτA
  have hF1mono : C'.IsMonomial F1 := hF1 ▸ hmono.mul (C'.isMonomial_of_valuation_eq_one he1R he1)
  set γ : ℕ → Ω := fun i => if i = 0 then 1 else (hasseDeriv i f).eval τ * F ^ (i - 1) / F1 ^ i with hγd
  have hγ2 : ∀ m, γ (m + 2) = σ (m + 2) * e2 ^ (m + 1) / e1 ^ (m + 2) := by
    intro m
    have h := hT (m + 2)
    rw [Nat.choose_eq_zero_of_lt (by omega : 1 < m + 2), Nat.cast_zero, zero_add] at h
    simp only [hγd, if_neg (by omega : m + 2 ≠ 0), show m + 2 - 1 = m + 1 by omega]
    rw [hF, hF1, div_eq_div_iff (pow_ne_zero _ (mul_ne_zero hu0 he10)) (pow_ne_zero _ he10)]
    apply mul_left_cancel₀ hd0
    linear_combination (u ^ (m + 1) * e2 ^ (m + 1) * e1 ^ (m + 2)) * h
  have hγ1 : γ 1 = 1 := by
    simp only [hγd, if_neg one_ne_zero, hasseDeriv_one', ← hF1d, Nat.sub_self, pow_zero, mul_one, pow_one]
    exact div_self hF10
  have hγ0 : γ 0 = 1 := by simp [hγd]
  have hγs : ∀ m, C'.IsMultipleOfFullMonomial (γ (m + 2)) ∧ w (γ (m + 2)) < 1 := by
    intro m
    rw [hγ2]
    constructor
    · rw [div_eq_mul_inv, mul_assoc, mul_comm]
      exact MonomialChart.IsMultipleOfFullMonomial.mul_left (mul_mem (pow_mem he2R _)
        (C'.inv_mem (pow_mem he1R _) (by rw [map_pow, he1, one_pow]))) (hσ _).1
    · rw [map_div₀, map_mul, map_pow, map_pow, he1, he2]
      simpa using (hσ _).2
  have hγK : ∀ i, γ i ∈ K := by
    intro i
    simp only [hγd]
    split_ifs
    · exact K.one_mem
    · exact div_mem (mul_mem (hAK (hDiA i)) (pow_mem (hAK hFA) _)) (pow_mem (hAK hF1A) _)
  have hγR : ∀ i, γ i ∈ C'.R := by
    intro i
    match i with
    | 0 => rw [hγ0]; exact C'.R.one_mem
    | 1 => rw [hγ1]; exact C'.R.one_mem
    | m + 2 => exact (hγs m).1.mem_localRing
  have hγden : ∀ {K'' : IntermediateField k Ω} (C'' : MonomialChart w K''), C''.IsMonomial F1 → ∀ i, C''.HasMonomialDenominator A (γ i) := by
    intro K'' C'' hm i
    simp only [hγd]
    split_ifs
    · exact MonomialChart.HasMonomialDenominator.of_mem A.one_mem
    · exact MonomialChart.HasMonomialDenominator.div (MonomialChart.HasMonomialDenominator.of_mem (mul_mem (hDiA i) (pow_mem hFA _)))
        (MonomialChart.HasMonomialDenominator.of_mem (pow_mem hF1A i)) (hm.pow i)
  set A' : Subalgebra k Ω := A ⊔ Algebra.adjoin k (Set.range γ) with hA'd
  have hA'R : A' ≤ C'.R := sup_le hAR (Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hγR i))
  have hA'K : A' ≤ K.toSubalgebra := sup_le hAK (Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hγK i))
  have hγA' : ∀ i, γ i ∈ A' := fun i =>
    (le_sup_right : Algebra.adjoin k _ ≤ A') (Algebra.subset_adjoin ⟨i, rfl⟩)
  have hA'den : ∀ {K'' : IntermediateField k Ω} (C'' : MonomialChart w K''), C''.IsMonomial F1 → ∀ g ∈ A', C''.HasMonomialDenominator A g :=
    fun C'' hm => hasMonomialDenominator_sup_adjoin C'' (fun x hx => MonomialChart.HasMonomialDenominator.of_mem hx) (by
      rintro _ ⟨i, rfl⟩; exact hγden C'' hm i)
  set Z : Ω := -e2 / e1 with hZd
  have hZR : Z ∈ C'.R := by
    rw [hZd, div_eq_mul_inv]; exact mul_mem (neg_mem he2R) (C'.inv_mem he1R he1)
  have hZ1 : w Z = 1 := by rw [hZd, map_div₀, Valuation.map_neg, he1, he2, div_one]
  have hZ0 : Z ≠ 0 := by rintro h; rw [h, map_zero] at hZ1; exact zero_ne_one hZ1
  have hZc : w (Z - -1) < 1 := by
    have : Z - -1 = (σ 1 - σ 0) / e1 := by
      rw [hZd, eq_div_iff he10]; field_simp; rw [he1d, he2d]; ring
    rw [this, map_div₀, he1, div_one]
    exact lt_of_le_of_lt (w.map_sub _ _) (max_lt (hσ 1).2 (hσ 0).2)
  have hdZ : -d * Z = F / F1 := by
    rw [hF, hF1, hZd]; field_simp
  have hc'Z : c' = τ + F / (Z * F1) := by
    have : F / (Z * F1) = -d := by
      rw [hF, hF1, hZd]; field_simp
    rw [this, hd]; ring
  set R : Polynomial Ω := ∑ i ∈ Finset.range n, C (γ (i + 2)) * X ^ (n - 1 - i) with hRd
  set G : Polynomial Ω := X ^ (n + 1) + X ^ n + R with hGd
  have hRcoeff : ∀ j, R.coeff j = ∑ i ∈ Finset.range n, if j = n - 1 - i then γ (i + 2) else 0 := by
    intro j; rw [hRd, finsetSum_coeff]; simp only [coeff_C_mul_X_pow]
  have hRA' : ∀ j, R.coeff j ∈ A' := fun j => by
    rw [hRcoeff]
    exact Subalgebra.sum_mem _ fun i _ => by split_ifs; exacts [hγA' _, A'.zero_mem]
  have hRsmall : ∀ j, w (R.coeff j) < 1 := fun j => by
    rw [hRcoeff]
    exact w.map_sum_lt one_ne_zero fun i _ => by split_ifs; exacts [(hγs i).2, by simp]
  have hRdeg : R.natDegree ≤ n :=
    natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hGdeg : G.natDegree ≤ n + 1 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
      (max_le (natDegree_X_pow_le _) ((natDegree_X_pow_le _).trans (by omega)))) (hRdeg.trans (by omega)))
  have hGmonic : G.Monic := by
    refine monic_of_natDegree_le_of_coeff_eq_one (n + 1) hGdeg ?_
    rw [hGd, coeff_add, coeff_add, coeff_X_pow_self, coeff_X_pow, if_neg (by omega),
      coeff_eq_zero_of_natDegree_lt (by omega)]
    simp
  have hGA' : ∀ j, G.coeff j ∈ A' := by
    intro j
    rw [hGd, coeff_add, coeff_add, coeff_X_pow, coeff_X_pow]
    refine add_mem (add_mem ?_ ?_) (hRA' j) <;> split_ifs <;> first | exact A'.one_mem | exact A'.zero_mem
  have hGev : ∀ z, G.eval z = z ^ (n + 1) + z ^ n + ∑ i ∈ Finset.range n, γ (i + 2) * z ^ (n - 1 - i) := by
    intro z; simp [hGd, hRd, eval_finsetSum]
  have key : ∀ i ∈ Finset.range n, F * (γ (i + 2) * Z ^ (n - 1 - i)) =
      Z ^ (n + 1) * ((hasseDeriv (i + 2) f).eval τ * (-d) ^ (i + 2)) := by
    intro i hi
    obtain ⟨m, rfl⟩ : ∃ m, n = i + 1 + m := ⟨n - i - 1, by simp at hi; omega⟩
    rw [show i + 1 + m - 1 - i = m by omega]
    simp only [hγd, if_neg (by omega : i + 2 ≠ 0), show i + 2 - 1 = i + 1 by omega]
    have h2 : (-d) ^ (i + 2) * Z ^ (i + 2) = F ^ (i + 2) * (F1 ^ (i + 2))⁻¹ := by
      rw [← mul_pow, hdZ, div_pow, div_eq_mul_inv]
    linear_combination (-(Z ^ m * (hasseDeriv (i + 2) f).eval τ)) * h2
  have hterm1 : F * Z ^ n = Z ^ (n + 1) * ((hasseDeriv 1 f).eval τ * (-d) ^ 1) := by
    rw [hasseDeriv_one', ← hF1d, pow_one]
    have h1 : -d * Z * F1 = F := by rw [hdZ]; field_simp
    linear_combination (-(Z ^ n)) * h1
  have hterm0 : F * Z ^ (n + 1) = Z ^ (n + 1) * ((hasseDeriv 0 f).eval τ * (-d) ^ 0) := by
    rw [hasseDeriv_zero', ← hFd]; ring
  have hGZ : G.eval Z = 0 := by
    have hs : ∑ i ∈ Finset.range (n + 1 + 1), (hasseDeriv i f).eval τ * (-d) ^ i =
        ∑ i ∈ Finset.range n, (hasseDeriv (i + 2) f).eval τ * (-d) ^ (i + 2) +
          (hasseDeriv 1 f).eval τ * (-d) ^ 1 + (hasseDeriv 0 f).eval τ * (-d) ^ 0 := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have h : F * G.eval Z = Z ^ (n + 1) * 0 := by
      rw [hexp, hs, hGev, mul_add, mul_add, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum,
        Finset.sum_congr rfl key, hterm1, hterm0]
      ring
    rw [mul_zero] at h
    exact (mul_eq_zero.1 h).resolve_left hF0
  have hG'Z : w ((derivative G).eval Z) = 1 := by
    have hd' : (derivative G).eval Z = Z ^ n + ((n : Ω) * Z ^ (n - 1) * (Z - -1) + (derivative R).eval Z) := by
      rw [hGd, derivative_add, derivative_add, derivative_X_pow, derivative_X_pow]
      simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
      rcases n with _ | m
      · simp
      · push_cast
        ring
    have hsm : w ((n : Ω) * Z ^ (n - 1) * (Z - -1) + (derivative R).eval Z) < 1 := by
      refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ ?_)
      · rw [map_mul, map_mul, map_pow, hZ1, one_pow, mul_one]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_natCast_le_one n)) hZc
      · refine valuation_eval_lt_one_of_coeff_lt_one (fun j => ?_) hZ1.le
        rw [coeff_derivative, map_mul]
        have h1 : w ((j : Ω) + 1) ≤ 1 := by
          have := valuation_natCast_le_one (w := w) (j + 1); push_cast at this; exact this
        exact lt_of_le_of_lt (mul_le_of_le_one_right' h1) (hRsmall _)
    rw [hd', w.map_add_eq_of_lt_left (by rw [map_pow, hZ1, one_pow]; exact hsm), map_pow, hZ1, one_pow]
  have hH : IsHenselianRoot w A' G (-1) Z := ⟨hGmonic, hGA', A'.neg_mem A'.one_mem, hGZ, hG'Z, hZc⟩
  have hfull : C'.IsMultipleOfFullMonomial (G.eval (-1)) := by
    rw [hGev, show (-1 : Ω) ^ (n + 1) + (-1) ^ n = 0 by rw [pow_succ]; ring, zero_add]
    refine MonomialChart.IsMultipleOfFullMonomial.sum _ fun i _ => ?_
    rw [mul_comm]
    exact MonomialChart.IsMultipleOfFullMonomial.mul_left (pow_mem (C'.R.neg_mem C'.R.one_mem) _) (hγs i).1
  have hZB : Z ∈ A' ⊔ Algebra.adjoin k {Z} :=
    (le_sup_right : Algebra.adjoin k {Z} ≤ A' ⊔ _) (Algebra.subset_adjoin rfl)
  have hAB : A ≤ A' ⊔ Algebra.adjoin k {Z} := le_sup_left.trans le_sup_left
  have hden : C'.HasMonomialDenominatorsOver (A' ⊔ Algebra.adjoin k {Z}) := by
    refine MonomialChart.HasMonomialDenominatorsOver.of_hasMonomialDenominator hC' (sup_le hA'R (Algebra.adjoin_le (by rintro _ rfl; exact hZR)))
      (hasMonomialDenominator_sup_adjoin C' (fun x hx => MonomialChart.HasMonomialDenominator.of_mem (hAB hx)) ?_)
    rintro _ rfl
    rw [hc'Z]
    exact MonomialChart.HasMonomialDenominator.add (MonomialChart.HasMonomialDenominator.of_mem (hAB hτA)) (MonomialChart.HasMonomialDenominator.div (MonomialChart.HasMonomialDenominator.of_mem (hAB hFA))
      (MonomialChart.HasMonomialDenominator.of_mem (mul_mem hZB (hAB hF1A))) ((C'.isMonomial_of_valuation_eq_one hZR hZ1).mul hF1mono))
  have hmin' : C'.MinimalDegreeOrNormalDenominators K A' G.natDegree Z := by
    rcases hmin with h | h
    · left
      rw [hn] at h
      have hc'int : IsIntegral K c' := by
        by_contra hni; rw [minpoly.eq_zero hni, natDegree_zero] at h; omega
      have hZint : IsIntegral K Z := isIntegral_of_monic_of_coeff_mem hGmonic (fun j => hA'K (hGA' j)) hGZ
      have hb : ∀ y : Ω, ∀ x ∈ K, x ∈ IntermediateField.adjoin K {y} := fun y x hx =>
        IntermediateField.algebraMap_mem _ (⟨x, hx⟩ : K)
      have hadj : IntermediateField.adjoin K {c'} = IntermediateField.adjoin K {Z} := by
        apply le_antisymm
        · rw [IntermediateField.adjoin_simple_le_iff, hc'Z]
          exact add_mem (hb _ _ (hAK hτA)) (div_mem (hb _ _ (hAK hFA))
            (mul_mem (IntermediateField.mem_adjoin_simple_self K Z) (hb _ _ (hAK hF1A))))
        · rw [IntermediateField.adjoin_simple_le_iff]
          have hZe : Z = F / F1 / (c' - τ) := by
            rw [hc'τ, eq_div_iff (neg_ne_zero.2 hd0), ← hdZ]; ring
          rw [hZe]
          exact div_mem (div_mem (hb _ _ (hAK hFA)) (hb _ _ (hAK hF1A)))
            (sub_mem (IntermediateField.mem_adjoin_simple_self K c') (hb _ _ (hAK hτA)))
      rw [← IntermediateField.adjoin.finrank hZint, ← hadj, IntermediateField.adjoin.finrank hc'int]
      omega
    · right
      intro g hg hgi
      exact hasMonomialDenominator_of_isIntegral_of_le C' le_sup_left (hA'den C' hF1mono) hAK h hg hgi
  obtain ⟨C, hC⟩ := hD K K' A' G (-1) Z hKK' hA'K hH C' hden hfull hmin'
  have hCm : C.IsMonomial F1 := ((hC.2.1 F1 (hAK hF1A)).2.1).2 hF1mono
  exact ⟨C, Z, MonomialChart.HasMonomialDenominatorsOver.of_hasMonomialDenominator hC.1 (le_sup_left.trans hC.1.1) (hA'den C hCm), hC.2⟩

end DescentOfAdjoinedRoot
end Desingularization.SemistableReduction.Charts
