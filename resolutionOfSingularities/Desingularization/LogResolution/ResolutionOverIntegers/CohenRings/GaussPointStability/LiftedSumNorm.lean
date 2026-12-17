import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LiftedCoordinateNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.NearPointSeminorm
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SaturatedMonomialAlgebra
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart
open NNReal
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O}

theorem untiltNorm_lift_sum_eq_of_isNear (hN : UntiltNormIsValuation V) {n : ℕ} {S : Type*} [CommRing S] {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S}
    {j j' : S →+* WittVector p O} {τ τ' : Fin n → O} (hl : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ)
    (hl' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j' τ')
    {ξ ξ' : WittVector p O} (hξ : IsDistinguished V ξ) (hξ' : IsDistinguished V ξ') (hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j j')
    (hD : ∀ i ∈ C.xs, untiltNorm V ξ' (j' (C.coord i) - j (C.coord i)) < V.v (τ i))
    (hτ : ∀ i ∈ C.xs, V.v (τ' i) = V.v (τ i))
    {r : ℕ} (s : Fin r → S) (a : Fin r → Fin n → ℕ) (ha : ∀ m i, i ∉ C.xs → a m i = 0)
    (Λ : ℝ≥0) (hΛ : 0 < Λ) (hle : ∀ m, ∏ i, V.v (τ i) ^ a m i ≤ Λ)
    (hP : untiltNorm V ξ (j (∑ m, s m * ∏ i, C.coord i ^ a m i)) = Λ) :
    untiltNorm V ξ' (j' (∑ m, s m * ∏ i, C.coord i ^ a m i)) = Λ := by
  obtain ⟨μ, hμ⟩ := V.exists_val Λ hΛ (hP ▸ untiltNorm_le_one hN hξ _)
  have hdj' : IsDistinguished V (j' (C.definingEquation p)) :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.liftEquationIsDistinguished_of_isDistinguishedSubTeichmuller (n := n) (S := S) (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isDistinguishedSubTeichmuller V) C j' τ' hl'
  have hW : ∀ m, ∃ W : WittVector p O, IsUnit W ∧
      j (∏ i, C.coord i ^ a m i) = WittVector.teichmuller p (∏ i, τ i ^ a m i) * W :=
    fun m => exists_isUnit_map_prod_pow_eq_mul hl (a m) (ha m)
  choose W _ hWe using hW
  have hdiv : ∀ m, μ ∣ ∏ i, τ i ^ a m i := fun m => V.dvd_of_le _ _ (by
    rw [map_prod, hμ]
    exact le_trans (le_of_eq (Finset.prod_congr rfl fun i _ => map_pow _ _ _)) (hle m))
  choose b hb using hdiv
  set Y : WittVector p O := ∑ m, j (s m) * (WittVector.teichmuller p (b m) * W m) with hY
  have hjY : j (∑ m, s m * ∏ i, C.coord i ^ a m i) = WittVector.teichmuller p μ * Y := by
    rw [map_sum, hY, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, hWe m, hb m, map_mul]
    ring
  have hY1 : untiltNorm V ξ Y = 1 := by
    have h := hP
    rw [hjY, untiltNorm_mul hN hξ, (hN ξ hξ).1 μ, hμ] at h
    exact (mul_eq_left₀ hΛ.ne').1 h
  have hY0 : V.v (Y.coeff 0) = 1 := by
    by_contra hc
    have h := UntiltNormKernel.untiltNorm_lt_one_of_v_coeff_zero_lt_one V hN hξ Y (lt_of_le_of_ne (V.le_one _) hc)
    rw [hY1] at h
    exact lt_irrefl _ h
  have hY1' : untiltNorm V ξ' Y = 1 :=
    GaussNormGenericPoint.untiltNorm_eq_one_of_valuation_coeff_zero V hN hξ' Y hY0 (hN ξ' hξ').2.2.2.2.2.2.2.2.2.2
  have hj' : untiltNorm V ξ' (j (∑ m, s m * ∏ i, C.coord i ^ a m i)) = Λ := by
    rw [hjY, untiltNorm_mul hN hξ', (hN ξ' hξ').1 μ, hμ, hY1', mul_one]
  have hdiff : untiltNorm V ξ' (j' (∑ m, s m * ∏ i, C.coord i ^ a m i) -
      j (∑ m, s m * ∏ i, C.coord i ^ a m i)) < Λ := by
    rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine untiltNorm_sum_lt hN hξ' _ _ Λ hΛ fun m _ => ?_
    rw [map_mul, map_mul]
    have e : j' (s m) * j' (∏ i, C.coord i ^ a m i) - j (s m) * j (∏ i, C.coord i ^ a m i) =
        (j' (s m) - j (s m)) * j' (∏ i, C.coord i ^ a m i) +
          j (s m) * (j' (∏ i, C.coord i ^ a m i) - j (∏ i, C.coord i ^ a m i)) := by ring
    rw [e]
    refine lt_of_le_of_lt (untiltNorm_add_le_max hN hξ' _ _) (max_lt ?_ ?_)
    · rw [untiltNorm_mul hN hξ']
      have h1 : untiltNorm V ξ' (j' (s m) - j (s m)) < 1 := by
        apply UntiltNormKernel.untiltNorm_lt_one_of_v_coeff_zero_lt_one V hN hξ'
        have h := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftSeminorm.valuation_constantCoeff_sub_lt_one_of_isNear hdj' hsc (s m)
        rwa [WittVector.constantCoeff_apply] at h
      have h2 : untiltNorm V ξ' (j' (∏ i, C.coord i ^ a m i)) ≤ Λ := by
        rw [untiltNorm_lift_prod_coord_pow hN hξ' hl' (a m) (ha m)]
        calc ∏ i, V.v (τ' i) ^ a m i = ∏ i, V.v (τ i) ^ a m i :=
              Finset.prod_congr rfl fun i _ => by
                by_cases hi : i ∈ C.xs
                · rw [hτ i hi]
                · rw [ha m i hi, pow_zero, pow_zero]
          _ ≤ Λ := hle m
      calc _ ≤ untiltNorm V ξ' (j' (s m) - j (s m)) * Λ := mul_le_mul_of_nonneg_left h2 zero_le
        _ < 1 * Λ := mul_lt_mul_of_pos_right h1 hΛ
        _ = Λ := one_mul _
    · rw [untiltNorm_mul hN hξ']
      refine lt_of_le_of_lt (mul_le_of_le_one_left zero_le (untiltNorm_le_one hN hξ' _)) ?_
      refine lt_of_lt_of_le ?_ (hle m)
      rw [map_prod, map_prod]
      simp only [map_pow]
      have hs1 : ∏ i, j' (C.coord i) ^ a m i = ∏ i ∈ C.xs, j' (C.coord i) ^ a m i :=
        (Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by rw [ha m i hi, pow_zero]).symm
      have hs2 : ∏ i, j (C.coord i) ^ a m i = ∏ i ∈ C.xs, j (C.coord i) ^ a m i :=
        (Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by rw [ha m i hi, pow_zero]).symm
      have hs3 : ∏ i, V.v (τ i) ^ a m i = ∏ i ∈ C.xs, V.v (τ i) ^ a m i :=
        (Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by rw [ha m i hi, pow_zero]).symm
      rw [hs1, hs2, hs3]
      exact untiltNorm_prod_pow_sub_prod_pow_lt hN hξ' C.xs _ _ (a m) (fun i => V.v (τ i)) (fun i hi => valuation_pos_of_isLift_of_mem_logCoords hl hi)
        (fun i hi => by rw [untiltNorm_lift_coord hN hξ' hl' hi, hτ i hi]) (fun i hi => untiltNorm_lift_coord hN hξ' hl hi) hD
  have e : j' (∑ m, s m * ∏ i, C.coord i ^ a m i) = j (∑ m, s m * ∏ i, C.coord i ^ a m i) +
      (j' (∑ m, s m * ∏ i, C.coord i ^ a m i) - j (∑ m, s m * ∏ i, C.coord i ^ a m i)) := by ring
  rw [e, untiltNorm_add_eq_of_lt hN hξ' _ _ (hj'.symm ▸ hdiff), hj']
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SaturatedMonomialAlgebra
