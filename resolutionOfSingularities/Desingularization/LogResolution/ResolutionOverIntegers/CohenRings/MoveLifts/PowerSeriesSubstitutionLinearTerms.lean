import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedTaylorPresentation

open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedReparametrization

variable {K : Type u} [Field K]

theorem coeff_single_one_mul {σ : Type} (j : σ) (F G : MvPowerSeries σ K) :
    coeff (Finsupp.single j 1) (F * G) =
      constantCoeff F * coeff (Finsupp.single j 1) G + coeff (Finsupp.single j 1) F * constantCoeff G := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single]
  simp [Finset.Nat.antidiagonal_succ]

theorem constantCoeff_subst_of_constantCoeff_eq_zero {σ τ : Type} [Finite σ] (c : σ → MvPowerSeries τ K)
    (hc : ∀ j, constantCoeff (c j) = 0) (F : MvPowerSeries σ K) :
    constantCoeff (subst c F) = constantCoeff F := by
  have ha : HasSubst c := hasSubst_of_constantCoeff_zero hc
  have h1 : F = C (constantCoeff F) + (F - C (constantCoeff F)) := by ring
  have h2 : constantCoeff (F - C (constantCoeff F)) = 0 := by simp
  rw [h1, subst_add ha, subst_C, map_add, constantCoeff_subst_eq_zero ha hc h2]
  simp

theorem exists_eq_single_of_degree_eq_one {σ : Type} (d : σ →₀ ℕ) (h : d.degree = 1) :
    ∃ j, d = Finsupp.single j 1 := by
  classical
  have hne : d ≠ 0 := by rintro rfl; simp at h
  obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by
    by_contra hc; push Not at hc; exact hne (Finsupp.ext hc)
  have hs := Finsupp.single_add_erase j d
  have hdeg : (Finsupp.single j (d j)).degree + (d.erase j).degree = 1 := by
    rw [← map_add, hs, h]
  rw [Finsupp.degree_single] at hdeg
  have h1 : d j = 1 := by omega
  have h2 : (d.erase j).degree = 0 := by omega
  rw [Finsupp.degree_eq_zero_iff] at h2
  exact ⟨j, by rw [← hs, h2, h1, add_zero]⟩

theorem coeff_single_one_subst {σ τ : Type} [Fintype σ] (c : σ → MvPowerSeries τ K)
    (hc : ∀ j, constantCoeff (c j) = 0) (F : MvPowerSeries σ K) (l : τ) :
    coeff (Finsupp.single l 1) (subst c F) =
      ∑ j, coeff (Finsupp.single j 1) F * coeff (Finsupp.single l 1) (c j) := by
  classical
  have ha : HasSubst c := hasSubst_of_constantCoeff_zero hc
  set G : MvPowerSeries σ K :=
    F - C (constantCoeff F) - ∑ j, C (coeff (Finsupp.single j 1) F) * X j with hG
  have hG2 : (2 : ℕ∞) ≤ G.order := by
    refine nat_le_order (fun d hd => ?_)
    have hd' : d.degree < 2 := by exact_mod_cast hd
    rcases (show d.degree = 0 ∨ d.degree = 1 by omega) with h0 | h1
    · rw [Finsupp.degree_eq_zero_iff] at h0
      subst h0
      simp [hG, map_sum]
    · obtain ⟨j, rfl⟩ := exists_eq_single_of_degree_eq_one d h1
      simp [hG, coeff_C, coeff_X, map_sum, coeff_C_mul, Finsupp.single_left_inj]
  have hF : F = C (constantCoeff F) + ∑ j, C (coeff (Finsupp.single j 1) F) * X j + G := by
    rw [hG]; ring
  have hsG : coeff (Finsupp.single l 1) (subst c G) = 0 := by
    apply coeff_of_lt_order
    have h1 : (1 : ℕ∞) ≤ ⨅ i, (c i).order :=
      le_iInf fun i => one_le_order_iff_constCoeff_eq_zero.mpr (hc i)
    have h3 := le_order_subst ha G
    have h4 : (1 : ℕ∞) * 2 ≤ (⨅ i, (c i).order) * G.order := mul_le_mul' h1 hG2
    simp only [Finsupp.degree_single, Nat.cast_one]
    have h6 : (2 : ℕ∞) ≤ (subst c G).order := le_trans (by simpa using h4) h3
    exact lt_of_lt_of_le (by norm_num) h6
  conv_lhs => rw [hF]
  rw [subst_add ha, subst_add ha, subst_C, map_add, map_add, hsG, add_zero, coeff_C,
    if_neg (by simp), zero_add, ← coe_substAlgHom ha, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coe_substAlgHom, subst_mul ha, subst_C, subst_X ha, coeff_C_mul]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedReparametrization
