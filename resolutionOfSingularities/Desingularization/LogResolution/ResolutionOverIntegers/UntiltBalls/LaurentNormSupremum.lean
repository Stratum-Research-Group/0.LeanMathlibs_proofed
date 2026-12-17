import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ShiftedLaurentPolynomial
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormGenericPointLaurent

open NNReal Cardinal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormTeichmullerMonomials Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormGenericPoint

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem exists_polynomial_untiltNorm_sum_eq_sup {V : PerfectCompleteValuation p O} (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    {l : ℕ} (S : Finset (Fin l →₀ ℤ)) (x : (Fin l →₀ ℤ) → WittVector p O) :
    ∃ g : MvPolynomial (Fin l) O, (∃ I, V.v (g.coeff I) = 1) ∧
      ∀ γ : Fin l → Oˣ, V.v (MvPolynomial.eval (fun k => (γ k : O)) g) = 1 →
        untiltNorm V ξ (∑ J ∈ S, x J * teichmullerMonomial γ J) = S.sup fun J => untiltNorm V ξ (x J) := by
  classical
  obtain ⟨hT, hmul, -, -, hzero, -, hcong, hdiv, hex, -, -⟩ := hN ξ hξ
  have h1 : ∃ I, V.v ((1 : MvPolynomial (Fin l) O).coeff I) = 1 :=
    ⟨0, by rw [MvPolynomial.coeff_zero_one, map_one]⟩
  rcases S.eq_empty_or_nonempty with hS | hS
  · refine ⟨1, h1, fun γ _ => ?_⟩
    subst hS
    simp [(hzero 0).mpr (Ideal.zero_mem _)]
  obtain ⟨J0, hJ0, hmax⟩ := Finset.exists_mem_eq_sup S hS fun J => untiltNorm V ξ (x J)
  by_cases hm0 : untiltNorm V ξ (x J0) = 0
  · refine ⟨1, h1, fun γ _ => le_antisymm (untiltNorm_sum_mul_teichmullerMonomial_le hN hξ S x _) ?_⟩
    rw [hmax, hm0]
    exact zero_le
  obtain ⟨c, hc⟩ := hex (x J0)
  have hcpos : 0 < V.v c := by rw [← hc]; exact pos_iff_ne_zero.mpr hm0
  have hz : ∀ J, ∃ z : WittVector p O, J ∈ S →
      x J - WittVector.teichmuller p c * z ∈ Ideal.span {ξ} := by
    intro J
    by_cases hJ : J ∈ S
    · obtain ⟨z, hz⟩ := hdiv (x J) (WittVector.teichmuller p c) (by
        rw [hT, ← hc, ← hmax]
        exact Finset.le_sup (f := fun J => untiltNorm V ξ (x J)) hJ)
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => absurd h hJ⟩
  choose z hz using hz
  have hz0 : untiltNorm V ξ (z J0) = 1 := by
    have h1 : untiltNorm V ξ (x J0) = V.v c * untiltNorm V ξ (z J0) := by
      rw [hcong (x J0) (WittVector.teichmuller p c * z J0) (hz J0 hJ0), hmul, hT]
    rw [hc] at h1
    exact ((mul_eq_left₀ hcpos.ne').mp h1.symm)
  refine ⟨shiftedLaurentPoly S (fun J => (z J).coeff 0), ⟨shiftedExponent S J0, by
    rw [coeff_shiftedLaurentPoly_shiftedExponent S _ hJ0]; exact (untiltNorm_eq_one_iff hN hξ _).mp hz0⟩, fun γ hγ => ?_⟩
  rw [v_eval_shiftedLaurentPoly] at hγ
  have hsum : (∑ J ∈ S, x J * teichmullerMonomial γ J) - WittVector.teichmuller p c * ∑ J ∈ S, z J * teichmullerMonomial γ J
      ∈ Ideal.span {ξ} := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun J hJ => ?_
    have : x J * teichmullerMonomial γ J - WittVector.teichmuller p c * (z J * teichmullerMonomial γ J)
        = (x J - WittVector.teichmuller p c * z J) * teichmullerMonomial γ J := by ring
    rw [this]
    exact Ideal.mul_mem_right _ _ (hz J hJ)
  have hs1 : untiltNorm V ξ (∑ J ∈ S, z J * teichmullerMonomial γ J) = 1 := by
    rw [untiltNorm_eq_one_iff hN hξ, ← WittVector.constantCoeff_apply, map_sum]
    simp only [map_mul, WittVector.constantCoeff_apply, coeff_zero_teichmullerMonomial]
    exact hγ
  rw [hcong _ _ hsum, hmul, hT, hs1, mul_one, ← hc, ← hmax]

theorem eq_one_and_eq_one_of_mul_eq_one {a b : ℝ≥0} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) : a = 1 ∧ b = 1 :=
  ⟨le_antisymm ha (by
    calc (1 : ℝ≥0) = a * b := h.symm
      _ ≤ a * 1 := mul_le_mul_of_nonneg_left hb zero_le
      _ = a := mul_one a),
   le_antisymm hb (by
    calc (1 : ℝ≥0) = a * b := h.symm
      _ ≤ 1 * b := mul_le_mul_of_nonneg_right ha zero_le
      _ = b := one_mul b)⟩

theorem v_eq_one_of_v_prod_eq_one (V : PerfectCompleteValuation p O) {l : ℕ} (β : Fin l → O) (h : V.v (∏ k, β k) = 1) (k : Fin l) :
    V.v (β k) = 1 := by
  classical
  rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)] at h
  exact (eq_one_and_eq_one_of_mul_eq_one (V.le_one _)
    (Finset.prod_le_one₀ (fun _ _ => zero_le) fun j _ => V.le_one _) h).1

noncomputable def allOnes (l : ℕ) : Fin l →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => 1

theorem eval_monomial_allOnes {l : ℕ} (β : Fin l → O) :
    MvPolynomial.eval β (MvPolynomial.monomial (allOnes l) (1 : O)) = ∏ k, β k := by
  rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp [allOnes]

theorem exists_common_untiltNorm_sum_eq_sup {V : PerfectCompleteValuation p O} (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    {l : ℕ} {ι : Type u} (S : ι → Finset (Fin l →₀ ℤ)) (x : ι → (Fin l →₀ ℤ) → WittVector p O)
    (hcard : Cardinal.mk ι < Cardinal.mk (ResClasses V)) :
    ∃ γ : Fin l → Oˣ, ∀ i, untiltNorm V ξ (∑ J ∈ S i, x i J * teichmullerMonomial γ J) =
      (S i).sup fun J => untiltNorm V ξ (x i J) := by
  choose g hg1 hg2 using fun i => exists_polynomial_untiltNorm_sum_eq_sup hN hξ (S i) (x i)
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i0⟩⟩
  · exact ⟨fun _ => 1, fun i => isEmptyElim i⟩
  obtain ⟨β, hβ⟩ := exists_forall_valuation_eval_eq_one V (fun i => g i * MvPolynomial.monomial (allOnes l) 1)
    (fun i => by
      obtain ⟨I, hI⟩ := hg1 i
      exact ⟨I + allOnes l, by rw [MvPolynomial.coeff_mul_monomial, mul_one]; exact hI⟩) hcard
  have hsplit : ∀ i, V.v (MvPolynomial.eval β (g i)) = 1 ∧ V.v (∏ k, β k) = 1 := fun i => by
    have := hβ i
    rw [map_mul, eval_monomial_allOnes, map_mul] at this
    exact eq_one_and_eq_one_of_mul_eq_one (V.le_one _) (V.le_one _) this
  have hb : ∀ k, V.v (β k) = 1 := v_eq_one_of_v_prod_eq_one V β (hsplit i0).2
  let γ : Fin l → Oˣ := fun k => (isUnit_of_v_eq_one V (hb k)).unit
  have hγ : (fun k => (γ k : O)) = β := funext fun k => IsUnit.unit_spec _
  exact ⟨γ, fun i => hg2 i γ (by rw [hγ]; exact (hsplit i).1)⟩

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormGenericPointLaurent
