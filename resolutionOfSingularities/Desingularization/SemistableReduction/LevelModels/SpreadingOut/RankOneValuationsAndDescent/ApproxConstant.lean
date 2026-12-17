import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ProjectionCombination
open scoped BigOperators
open MvPowerSeries IsLocalRing
open Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX

universe u
namespace Desingularization.SemistableReduction.LevelSubrings.MonomialHasseProjection

section
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] [IsLocalRing A] {σ : Type} [Fintype σ] [DecidableEq σ] (S : Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.HasseMonomialData k A σ)

theorem coeffProdOneAddXZPow_zero (N : σ →₀ ℕ) : (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coeffProdOneAddXZPow (0 : σ → ℤ) N : k) = if N = 0 then 1 else 0 := by
  classical
  show coeff N ((Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.prodOneAddXZPow (0 : σ → ℤ) : (MvPowerSeries σ k)ˣ) : MvPowerSeries σ k) = _
  have : (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.prodOneAddXZPow (0 : σ → ℤ) : (MvPowerSeries σ k)ˣ) = 1 := by simp [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.prodOneAddXZPow]
  rw [this, Units.val_one, coeff_one]

theorem exists_sum_coeffProdOneAddXZPow_eq_ite (Fl : Finset (σ → ℤ)) (hFl : ∀ p ∈ Fl, S.Valid p) (p0 : σ → ℤ) (hp0 : p0 ∈ Fl) :
    ∃ (T : Finset (σ →₀ ℕ)) (c : (σ →₀ ℕ) → k), (∀ N ∈ T, ∀ i, S.isW i = true → N i = 0) ∧
      ∀ p ∈ Fl, ∑ N ∈ T, c N * Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coeffProdOneAddXZPow p N = if p = p0 then 1 else 0 := by
  classical
  obtain ⟨c₀, hc₀⟩ := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.exists_finsupp_sum_coeff_prodOneAddXZPow_eq_ite (k := k) Fl p0 hp0
  refine ⟨c₀.support.filter (fun N => ∀ i, S.isW i = true → N i = 0), c₀,
    fun N hN => (Finset.mem_filter.1 hN).2, fun p hp => ?_⟩
  rw [← hc₀ p hp, Finsupp.sum]
  refine Finset.sum_filter_of_ne fun N _ hne => ?_
  by_contra hw
  push Not at hw
  obtain ⟨i, hi, hNi⟩ := hw
  exact hne (by rw [S.coeff_eq_zero_of_exists_isW p N (hFl p hp) ⟨i, hi, hNi⟩, mul_zero])

theorem monomial_zero_notMem_maximalIdeal : S.mon 0 ∉ maximalIdeal A := by
  rw [S.mon_zero]
  exact fun h => (Ideal.ne_top_iff_one _).1 (IsLocalRing.maximalIdeal.isMaximal A).ne_top h

variable [IsNoetherianRing A]

theorem exists_mem_maximalIdeal_pow_of_isApproxConstant (hA : S.ExistsApproxConstantLift) (n : ℕ) : ∃ Dn : ℕ, ∀ l ∈ maximalIdeal A, S.IsApproxConstant (n + Dn) l → l ∈ maximalIdeal A ^ n := by
  classical
  set Fl := insert (0 : σ → ℤ) (S.finite_setOf_monomial_not_mem_maximalIdeal_pow n).toFinset with hFl
  have hval : ∀ p ∈ Fl, S.Valid p := by
    intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact S.valid_zero
    · exact ((S.finite_setOf_monomial_not_mem_maximalIdeal_pow n).mem_toFinset.1 hp).1
  have hsep := fun p0 (h : p0 ∈ Fl) => exists_sum_coeffProdOneAddXZPow_eq_ite S Fl hval p0 h
  choose T c hT hc using hsep
  set Dm := Fl.attach.sup (fun q => (T q.1 q.2).sup Finsupp.degree) with hDm
  have hD : ∀ p0 (h : p0 ∈ Fl), ∀ N ∈ T p0 h, N.degree ≤ Dm := by
    intro p0 h N hN
    have h1 : N.degree ≤ (T p0 h).sup Finsupp.degree := Finset.le_sup (f := Finsupp.degree) hN
    have h2 := Finset.le_sup (f := fun q : Fl => (T q.1 q.2).sup Finsupp.degree) (Finset.mem_attach Fl ⟨p0, h⟩)
    exact h1.trans h2
  refine ⟨Dm, fun l hl hLc => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  obtain ⟨F, l', hF, he⟩ := S.hasApproxMonomialExpansion_of_mem_pow hA (n + Dm) 1 (n - 1) l (by simpa using hl)
  rw [show 1 + (n - 1) = n by omega] at he
  set F' := F.filter (fun p => S.mon p ∉ maximalIdeal A ^ n) with hF'
  have he' : l - ∑ p ∈ F', l' p * S.mon p ∈ maximalIdeal A ^ n := by
    have hsplit := Finset.sum_filter_add_sum_filter_not F (fun p => S.mon p ∉ maximalIdeal A ^ n) (fun p => l' p * S.mon p)
    have hrest : ∑ p ∈ F.filter (fun p => ¬ S.mon p ∉ maximalIdeal A ^ n), l' p * S.mon p ∈ maximalIdeal A ^ n :=
      Ideal.sum_mem _ fun p hp => Ideal.mul_mem_left _ _ (by simpa using (Finset.mem_filter.1 hp).2)
    have := Ideal.add_mem _ he hrest
    rw [← hsplit] at this
    convert this using 1
    ring
  have hF'l : ∀ p ∈ F', p ∈ Fl := by
    intro p hp
    obtain ⟨hpF, hpn⟩ := Finset.mem_filter.1 hp
    exact Finset.mem_insert_of_mem ((S.finite_setOf_monomial_not_mem_maximalIdeal_pow n).mem_toFinset.2 ⟨(hF p hpF).1, hpn⟩)
  have hterm : ∀ p ∈ F', l' p * S.mon p ∈ maximalIdeal A ^ n := by
    intro p hp
    have hpF := (Finset.mem_filter.1 hp).1
    have hpl := hF'l p hp
    have hp0 : p ≠ 0 := by
      rintro rfl
      exact monomial_zero_notMem_maximalIdeal S (by simpa using (hF 0 hpF).2.1)
    have h2 := projectionCombination_sum_sub_mem_maximalIdeal_pow S (T p hpl) (c p hpl) (hT p hpl) Dm (hD p hpl) (n + Dm) F' l'
      (fun q hq => ⟨(hF q (Finset.mem_filter.1 hq).1).1, (hF q (Finset.mem_filter.1 hq).1).2.2⟩)
    rw [show n + Dm - Dm = n by omega] at h2
    have hsum : ∑ q ∈ F', algebraMap k A (∑ N ∈ T p hpl, c p hpl N * Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coeffProdOneAddXZPow q N) * (l' q * S.mon q) = l' p * S.mon p := by
      rw [Finset.sum_congr rfl fun q hq => by rw [hc p hpl q (hF'l q hq)]]
      simp only [apply_ite (algebraMap k A), map_one, map_zero, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq' F' p, if_pos hp]
    rw [hsum] at h2
    have h3 := projectionCombination_mem S (T p hpl) (c p hpl) (maximalIdeal A ^ n) (fun N _ f hf => S.logHasseDeriv_mem_maximalIdeal_pow N hf) he'
    rw [projectionCombination_sub] at h3
    have hc0 : ∀ N ∈ T p hpl, N = 0 → c p hpl N = 0 := by
      rintro N hN rfl
      have h4 := hc p hpl 0 (Finset.mem_insert_self _ _)
      rw [if_neg (Ne.symm hp0)] at h4
      simp only [coeffProdOneAddXZPow_zero, mul_ite, mul_one, mul_zero] at h4
      rw [Finset.sum_ite_eq' (T p hpl) 0, if_pos hN] at h4
      exact h4
    have h1 : projectionCombination S (T p hpl) (c p hpl) l ∈ maximalIdeal A ^ n := by
      refine Ideal.sum_mem _ fun N hN => ?_
      by_cases hN0 : N = 0
      · rw [hc0 N hN hN0, map_zero, zero_mul]; exact Ideal.zero_mem _
      · refine Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ ?_)
        exact Ideal.pow_le_pow_right (by have := hD p hpl N hN; omega) (hLc N (hT p hpl N hN) hN0)
    have e : l' p * S.mon p = projectionCombination S (T p hpl) (c p hpl) l -
        (projectionCombination S (T p hpl) (c p hpl) l - projectionCombination S (T p hpl) (c p hpl) (∑ q ∈ F', l' q * S.mon q)) -
        (projectionCombination S (T p hpl) (c p hpl) (∑ q ∈ F', l' q * S.mon q) - l' p * S.mon p) := by ring
    rw [e]
    exact Ideal.sub_mem _ (Ideal.sub_mem _ h1 h3) h2
  have := Ideal.add_mem _ he' (Ideal.sum_mem _ hterm)
  rwa [sub_add_cancel] at this

end
end Desingularization.SemistableReduction.LevelSubrings.MonomialHasseProjection
