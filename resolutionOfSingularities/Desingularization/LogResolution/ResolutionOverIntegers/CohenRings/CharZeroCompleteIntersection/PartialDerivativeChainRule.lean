import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.ShearSubstitution

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.WeakJacobianCondition

open MvPowerSeries

theorem derivation_aeval {K : Type u} [CommRing K] {σ τ : Type*} [Fintype σ]
    (a : σ → MvPowerSeries τ K)
    (D : Derivation K (MvPowerSeries τ K) (MvPowerSeries τ K)) (p : MvPolynomial σ K) :
    D (MvPolynomial.aeval a p) = ∑ l, D (a l) * MvPolynomial.aeval a (MvPolynomial.pderiv l p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have key : ∀ l, MvPolynomial.aeval a (MvPolynomial.pderiv l (p * MvPolynomial.X i)) =
        MvPolynomial.aeval a (MvPolynomial.pderiv l p) * a i +
          if l = i then MvPolynomial.aeval a p else 0 := by
      intro l
      rw [Derivation.leibniz, MvPolynomial.pderiv_X]
      by_cases h : l = i
      · subst h; simp [add_comm, mul_comm]
      · simp [Ne.symm h, h, mul_comm]
    rw [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, hp]
    simp only [key, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, smul_eq_mul]
    rw [add_comm]
    congr 1
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    · exact mul_comm _ _

theorem pderiv_subst {K : Type u} [CommRing K] {n : ℕ} (a : Fin n → MvPowerSeries (Fin n) K)
    (ha : ∀ l, MvPowerSeries.constantCoeff (a l) = 0) (j : Fin n) (f : MvPowerSeries (Fin n) K) :
    MvPowerSeries.pderiv (R := K) j (MvPowerSeries.subst a f) =
      ∑ l, MvPowerSeries.pderiv (R := K) j (a l) * MvPowerSeries.subst a (MvPowerSeries.pderiv (R := K) l f) := by
  classical
  ext e
  set m := e.degree + 1 with hm
  set p := MvPowerSeries.truncTotal (m + 1) f with hp
  have h1 : coeff e (MvPowerSeries.pderiv (R := K) j (subst a f)) =
      coeff e (MvPowerSeries.pderiv (R := K) j (subst a (p : MvPowerSeries (Fin n) K))) := by
    rw [coeff_pderiv, coeff_pderiv]
    congr 1
    have hd : (e + Finsupp.single j 1).degree < m + 1 := by
      simp [hm, map_add]
    rw [← MvPowerSeries.coeff_truncTotal _ hd, truncTotal_subst_eq_truncTotal_truncTotal_subst ha,
      MvPowerSeries.coeff_truncTotal _ hd]
  have h2 : ∀ l, truncTotal m (subst a (MvPowerSeries.pderiv (R := K) l f)) =
      truncTotal m (subst a (MvPowerSeries.pderiv (R := K) l (p : MvPowerSeries (Fin n) K))) := by
    intro l
    rw [truncTotal_subst_eq_truncTotal_truncTotal_subst ha,
      truncTotal_subst_eq_truncTotal_truncTotal_subst ha (f := MvPowerSeries.pderiv (R := K) l (p : MvPowerSeries (Fin n) K))]
    congr 3
    ext d
    simp only [coeff_truncTotal_eq_ite]
    split_ifs with hd
    · rw [coeff_pderiv, coeff_pderiv, MvPolynomial.coeff_coe, hp,
        MvPowerSeries.coeff_truncTotal _ (by simp [map_add]; omega)]
    · rfl
  have hmul : ∀ g h h' : MvPowerSeries (Fin n) K, truncTotal m h = truncTotal m h' →
      coeff e (g * h) = coeff e (g * h') := by
    intro g h h' hh
    have he : e.degree < m := by omega
    rw [← coeff_truncTotal_mul_truncTotal_eq_coeff_mul g h he, hh,
      coeff_truncTotal_mul_truncTotal_eq_coeff_mul g h' he]
  rw [h1, map_sum]
  rw [Finset.sum_congr rfl fun l _ => hmul _ _ _ (h2 l), ← map_sum]
  congr 1
  rw [subst_coe, derivation_aeval]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pderiv_coe, subst_coe]

theorem pderiv_subst_shearSubst {κ : Type u} [Field κ] {n : ℕ} (w : Fin (n+1) → ℕ) (hw : ∀ i, 1 ≤ w i)
    (l : Fin (n+1)) :
    ∃ c : Fin (n+1) → MvPowerSeries (Fin (n+1)) κ, ∀ f : MvPowerSeries (Fin (n+1)) κ,
      MvPowerSeries.pderiv (R := κ) l (MvPowerSeries.subst (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.NoetherNormalizationComplete.shearSubst (R := κ) w) f) =
        ∑ k, c k * MvPowerSeries.subst (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.NoetherNormalizationComplete.shearSubst (R := κ) w)
          (MvPowerSeries.pderiv (R := κ) k f) := by
  refine ⟨fun k => MvPowerSeries.pderiv (R := κ) l (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.NoetherNormalizationComplete.shearSubst (R := κ) w k),
    fun f => pderiv_subst _ (fun i => ?_) l f⟩
  have : w i ≠ 0 := by have := hw i; omega
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.NoetherNormalizationComplete.shearSubst
  split_ifs <;> simp [zero_pow this]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.WeakJacobianCondition
