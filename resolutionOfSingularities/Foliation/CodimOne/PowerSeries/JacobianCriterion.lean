import Mathlib
import Foliation.CodimOne.PowerSeries.FormsStatements
import Foliation.CodimOne.PowerSeries.OrderFiltration
import Foliation.CodimOne.PowerSeries.AlgHomSubstitutionAndChainRule

universe u v w

open MvPowerSeries

namespace Foliation.CodimOne.PowerSeries

variable {K : Type u} [Field K]

lemma constantCoeff_pderiv_mul {σ : Type v} (k : σ) (c g : MvPowerSeries σ K) :
    constantCoeff (MvPowerSeries.pderiv (R := K) k (c * g)) =
      constantCoeff c * constantCoeff (MvPowerSeries.pderiv (R := K) k g) + constantCoeff g * constantCoeff (MvPowerSeries.pderiv (R := K) k c) := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]

lemma constantCoeff_eq_zero_of_mem_maximalIdeal {σ : Type v} (f : MvPowerSeries σ K)
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K)) : constantCoeff f = 0 := by
  by_contra h
  exact (IsLocalRing.mem_maximalIdeal _).mp hf (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h))

lemma mem_maximalIdeal_of_constantCoeff_eq_zero {σ : Type v} (f : MvPowerSeries σ K) (h : constantCoeff f = 0) :
    f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff, h]; exact not_isUnit_zero

lemma constantCoeff_pderiv_X {σ : Type v} [DecidableEq σ] (k i : σ) :
    constantCoeff (MvPowerSeries.pderiv (R := K) k (X i : MvPowerSeries σ K)) = if i = k then 1 else 0 := by
  by_cases h : i = k
  · subst h; simp
  · rw [pderiv_X_of_ne h, if_neg h, map_zero]

lemma constantCoeff_pderiv_sum {σ : Type v} {ι : Type*} (s : Finset ι) (k : σ) (g : ι → MvPowerSeries σ K) :
    constantCoeff (MvPowerSeries.pderiv (R := K) k (∑ i ∈ s, g i)) = ∑ i ∈ s, constantCoeff (MvPowerSeries.pderiv (R := K) k (g i)) := by
  rw [map_sum, map_sum]

lemma mem_maximalIdeal_sq_of_linearPart_eq_zero {σ : Type v} [Fintype σ] [DecidableEq σ] (f : MvPowerSeries σ K)
    (h0 : constantCoeff f = 0) (h1 : ∀ k, constantCoeff (MvPowerSeries.pderiv (R := K) k f) = 0) :
    f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) * IsLocalRing.maximalIdeal (MvPowerSeries σ K) := by
  rw [eq_sum_X_mul_quotientByVar f h0]
  refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul (mem_maximalIdeal_of_constantCoeff_eq_zero _ (constantCoeff_X i)) (mem_maximalIdeal_of_constantCoeff_eq_zero _ ?_)
  have := h1 i
  rw [eq_sum_X_mul_quotientByVar f h0, constantCoeff_pderiv_sum] at this
  simp_rw [constantCoeff_pderiv_mul, constantCoeff_X, MulZeroClass.zero_mul, zero_add, constantCoeff_pderiv_X, mul_ite, _root_.mul_one, MulZeroClass.mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
  exact this

end Foliation.CodimOne.PowerSeries

namespace Foliation.CodimOne.PowerSeries

open PowerSeries

theorem coordSystemIffJacobianInvertible : CoordSystemIffJacobianInvertible.{u, v} := by
  intro K _ σ _ _ z'
  set J : Matrix σ σ K := Matrix.of fun i j => constantCoeff (MvPowerSeries.pderiv (R := K) j (z' i)) with hJ
  constructor
  · intro hz
    have hc0 : ∀ j, constantCoeff (z' j) = 0 := fun j =>
      constantCoeff_eq_zero_of_mem_maximalIdeal _ (hz ▸ Ideal.subset_span ⟨j, rfl⟩)
    refine ⟨hc0, ?_⟩
    have hX : ∀ i, ∃ c : σ → MvPowerSeries σ K, ∑ j, c j • z' j = X i := by
      intro i
      have : (X i : MvPowerSeries σ K) ∈ Ideal.span (Set.range z') := hz ▸ mem_maximalIdeal_of_constantCoeff_eq_zero _ (constantCoeff_X i)
      exact (Submodule.mem_span_range_iff_exists_fun _).mp this
    choose c hc using hX
    apply Matrix.isUnit_det_of_left_inverse (B := Matrix.of fun i j => constantCoeff (c i j))
    ext i k
    rw [Matrix.mul_apply, Matrix.one_apply]
    have := congrArg (fun f => constantCoeff (MvPowerSeries.pderiv (R := K) k f)) (hc i)
    simp only [smul_eq_mul, constantCoeff_pderiv_sum, constantCoeff_pderiv_mul, hc0, MulZeroClass.zero_mul, add_zero, constantCoeff_pderiv_X] at this
    simpa [hJ] using this
  · rintro ⟨hc0, hdet⟩
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact mem_maximalIdeal_of_constantCoeff_eq_zero _ (hc0 j)
    set N := J⁻¹ with hN
    have hNJ : N * J = 1 := Matrix.nonsing_inv_mul J hdet
    have hfg : (IsLocalRing.maximalIdeal (MvPowerSeries σ K)).FG := by
      rw [maximalIdeal_eq_span_X]; exact Submodule.fg_span (Set.finite_range _)
    have hjac : IsLocalRing.maximalIdeal (MvPowerSeries σ K) ≤ Ideal.jacobson ⊥ := by
      rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    refine Submodule.le_of_le_smul_of_le_jacobson_bot hfg hjac ?_
    conv_lhs => rw [maximalIdeal_eq_span_X]
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    set y : MvPowerSeries σ K := ∑ j, C (N i j) * z' j with hy
    have hyz : y ∈ Ideal.span (Set.range z') :=
      Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
    have hr : X i - y ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) • IsLocalRing.maximalIdeal (MvPowerSeries σ K) := by
      rw [smul_eq_mul]
      apply mem_maximalIdeal_sq_of_linearPart_eq_zero
      · simp [hy, hc0]
      · intro k
        rw [map_sub, map_sub, hy, constantCoeff_pderiv_sum]
        simp only [constantCoeff_pderiv_mul, hc0, MulZeroClass.zero_mul, add_zero, constantCoeff_C, constantCoeff_pderiv_X]
        have := congrFun (congrFun hNJ i) k
        rw [Matrix.mul_apply, Matrix.one_apply] at this
        simp only [hJ, Matrix.of_apply] at this
        rw [this, sub_self]
    have : X i = y + (X i - y) := by ring
    rw [SetLike.mem_coe, this]
    exact Submodule.add_mem_sup hyz hr

end Foliation.CodimOne.PowerSeries
