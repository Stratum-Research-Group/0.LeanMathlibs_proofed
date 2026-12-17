import Desingularization.CommutativeAlgebra.MonomialProjection
import Desingularization.CommutativeAlgebra.ZeroVars
open scoped BigOperators
open MvPowerSeries IsLocalRing
open Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX

universe u
namespace Desingularization.SemistableReduction.LevelSubrings.MonomialHasseProjection

section
variable {k : Type u} [Field k] {σ : Type} [Fintype σ] [DecidableEq σ]

def eraseCoordinate (i₀ : σ) (p : σ → ℤ) : σ → ℤ := Function.update p i₀ 0

theorem eraseCoordinate_self (i₀ : σ) (p : σ → ℤ) : eraseCoordinate i₀ p i₀ = 0 := by simp [eraseCoordinate]

theorem zeroVarsRingHom_prodOneAddXZPow (i₀ : σ) (p : σ → ℤ) :
    Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.zeroVarsRingHom (fun i => i = i₀) ((Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.prodOneAddXZPow p : (MvPowerSeries σ k)ˣ) : MvPowerSeries σ k) =
      ((Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.prodOneAddXZPow (eraseCoordinate i₀ p) : (MvPowerSeries σ k)ˣ) : MvPowerSeries σ k) := by
  have : Units.map (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.zeroVarsRingHom (fun i => i = i₀) : MvPowerSeries σ k →+* MvPowerSeries σ k).toMonoidHom (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.prodOneAddXZPow p) = Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.prodOneAddXZPow (eraseCoordinate i₀ p) := by
    rw [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.prodOneAddXZPow, Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.prodOneAddXZPow, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_zpow]
    by_cases hi : i = i₀
    · subst hi
      rw [eraseCoordinate_self, zpow_zero]
      have h1 : Units.map (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.zeroVarsRingHom (fun j => j = i) : MvPowerSeries σ k →+* MvPowerSeries σ k).toMonoidHom (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.oneAddXUnit i) = 1 := by
        apply Units.ext
        rw [Units.coe_map, Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coe_oneAddXUnit]
        show Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.zeroVarsRingHom (fun j => j = i) (1 + X i) = 1
        rw [map_add, map_one, Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.zeroVarsRingHom_X, if_pos rfl, add_zero]
      rw [h1, one_zpow]
    · rw [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.map_zeroVarsRingHom_oneAddXUnit_of_not (fun j => j = i₀) hi]
      simp [eraseCoordinate, Function.update_of_ne hi]
  have h2 := congrArg Units.val this
  rw [Units.coe_map] at h2
  exact h2

theorem coeffProdOneAddXZPow_eraseCoordinate (i₀ : σ) (p : σ → ℤ) (N : σ →₀ ℕ) (hN : N i₀ = 0) : (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coeffProdOneAddXZPow p N : k) = Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coeffProdOneAddXZPow (eraseCoordinate i₀ p) N := by
  show coeff N _ = coeff N _
  rw [← zeroVarsRingHom_prodOneAddXZPow, Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coeff_zeroVarsRingHom, if_pos]
  intro i hi; rw [hi]; exact hN

theorem coeffProdOneAddXZPow_eraseCoordinate_eq_zero (i₀ : σ) (p : σ → ℤ) (N : σ →₀ ℕ) (hN : N i₀ ≠ 0) : (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coeffProdOneAddXZPow (eraseCoordinate i₀ p) N : k) = 0 :=
  Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coeff_prodOneAddXZPow_eq_zero _ i₀ (eraseCoordinate_self i₀ p) N hN
end

section
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] [IsLocalRing A] {σ : Type} [Fintype σ] [DecidableEq σ] (S : Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.HasseMonomialData k A σ)

def IsAdmissibleIndex (i₀ : σ) (N : σ →₀ ℕ) : Prop := N i₀ = 0 ∧ ∀ i, S.isW i = true → N i = 0

theorem exists_sum_coeffProdOneAddXZPow_eq_ite_eraseCoordinate (i₀ : σ) (Fl : Finset (σ → ℤ)) (hFl : ∀ p ∈ Fl, S.Valid p) (p0 : σ → ℤ) (hp0 : p0 ∈ Fl) :
    ∃ (T : Finset (σ →₀ ℕ)) (c : (σ →₀ ℕ) → k), (∀ N ∈ T, IsAdmissibleIndex S i₀ N) ∧
      ∀ p ∈ Fl, ∑ N ∈ T, c N * Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coeffProdOneAddXZPow p N = if eraseCoordinate i₀ p = eraseCoordinate i₀ p0 then 1 else 0 := by
  classical
  obtain ⟨c₀, hc₀⟩ := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.exists_finsupp_sum_coeff_prodOneAddXZPow_eq_ite (k := k) (Fl.image (eraseCoordinate i₀)) (eraseCoordinate i₀ p0) (Finset.mem_image_of_mem _ hp0)
  refine ⟨c₀.support.filter (fun N => IsAdmissibleIndex S i₀ N), c₀, fun N hN => (Finset.mem_filter.1 hN).2, fun p hp => ?_⟩
  rw [← hc₀ (eraseCoordinate i₀ p) (Finset.mem_image_of_mem _ hp), Finsupp.sum]
  have h1 : ∑ N ∈ c₀.support.filter (fun N => IsAdmissibleIndex S i₀ N), c₀ N * Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coeffProdOneAddXZPow p N =
      ∑ N ∈ c₀.support.filter (fun N => IsAdmissibleIndex S i₀ N), c₀ N * Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coeffProdOneAddXZPow (eraseCoordinate i₀ p) N :=
    Finset.sum_congr rfl fun N hN => by rw [coeffProdOneAddXZPow_eraseCoordinate i₀ p N (Finset.mem_filter.1 hN).2.1]
  rw [h1]
  refine Finset.sum_filter_of_ne fun N _ hne => ?_
  by_contra hadm
  apply hne
  by_cases h0 : N i₀ = 0
  · have hw : ∃ i, S.isW i = true ∧ N i ≠ 0 := by
      by_contra hno
      push Not at hno
      exact hadm ⟨h0, hno⟩
    rw [← coeffProdOneAddXZPow_eraseCoordinate i₀ p N h0, S.coeff_eq_zero_of_exists_isW p N (hFl p hp) hw, mul_zero]
  · rw [coeffProdOneAddXZPow_eraseCoordinate_eq_zero i₀ p N h0, mul_zero]

noncomputable def projectionCombination (T : Finset (σ →₀ ℕ)) (c : (σ →₀ ℕ) → k) (g : A) : A := ∑ N ∈ T, algebraMap k A (c N) * S.logHasseDeriv N g

theorem projectionCombination_sub (T : Finset (σ →₀ ℕ)) (c : (σ →₀ ℕ) → k) (a b : A) : projectionCombination S T c (a - b) = projectionCombination S T c a - projectionCombination S T c b := by
  simp only [projectionCombination, S.logHasseDeriv_sub, mul_sub, Finset.sum_sub_distrib]

theorem projectionCombination_mem (T : Finset (σ →₀ ℕ)) (c : (σ →₀ ℕ) → k) (J : Ideal A) (hJ : ∀ N ∈ T, ∀ f ∈ J, S.logHasseDeriv N f ∈ J) {g : A} (hg : g ∈ J) :
    projectionCombination S T c g ∈ J :=
  Ideal.sum_mem _ fun N hN => Ideal.mul_mem_left _ _ (hJ N hN g hg)

theorem projectionCombination_sum_sub_mem_maximalIdeal_pow (T : Finset (σ →₀ ℕ)) (c : (σ →₀ ℕ) → k) (hT : ∀ N ∈ T, ∀ i, S.isW i = true → N i = 0) (Dm : ℕ)
    (hD : ∀ N ∈ T, N.degree ≤ Dm) (n0 : ℕ) (F : Finset (σ → ℤ)) (l : (σ → ℤ) → A) (hl : ∀ p ∈ F, S.Valid p ∧ S.IsApproxConstant n0 (l p)) :
    projectionCombination S T c (∑ p ∈ F, l p * S.mon p) - ∑ p ∈ F, algebraMap k A (∑ N ∈ T, c N * Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coeffProdOneAddXZPow p N) * (l p * S.mon p) ∈
      maximalIdeal A ^ (n0 - Dm) := by
  classical
  have hSumLogHasseDeriv : ∑ N ∈ T, ∑ p ∈ F, algebraMap k A (c N) * (l p * S.logHasseDeriv N (S.mon p)) =
      ∑ p ∈ F, algebraMap k A (∑ N ∈ T, c N * Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coeffProdOneAddXZPow p N) * (l p * S.mon p) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun N _ => ?_
    rw [S.logHasseDeriv_monomial (hl p hp).1, map_mul]; ring
  have hdiff : projectionCombination S T c (∑ p ∈ F, l p * S.mon p) - ∑ p ∈ F, algebraMap k A (∑ N ∈ T, c N * Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coeffProdOneAddXZPow p N) * (l p * S.mon p) =
      ∑ N ∈ T, ∑ p ∈ F, algebraMap k A (c N) * (S.logHasseDeriv N (l p * S.mon p) - l p * S.logHasseDeriv N (S.mon p)) := by
    rw [← hSumLogHasseDeriv]
    simp only [projectionCombination, S.logHasseDeriv_sum, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  rw [hdiff]
  refine Ideal.sum_mem _ fun N hN => Ideal.sum_mem _ fun p hp => Ideal.mul_mem_left _ _ ?_
  exact Ideal.pow_le_pow_right (by have := hD N hN; omega) (S.logHasseDeriv_mul_sub_mul_mem_of_isApproxConstant (hl p hp).2 N (hT N hN) (S.mon p))

theorem isApproxConstant_of_le {n n' : ℕ} (h : n' ≤ n) {l : A} (hl : S.IsApproxConstant n l) : S.IsApproxConstant n' l :=
  fun N h1 h2 => Ideal.pow_le_pow_right (by omega) (hl N h1 h2)

end
end Desingularization.SemistableReduction.LevelSubrings.MonomialHasseProjection
