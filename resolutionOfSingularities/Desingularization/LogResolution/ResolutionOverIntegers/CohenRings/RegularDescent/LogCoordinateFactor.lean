import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.CoefficientDivisibility
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLift
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates

open MvPowerSeries Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement

universe u w w'

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n n' : ℕ} {S : Type w} {S' : Type w'} [CommRing S] [CommRing S']

theorem exists_isLift_comp_toRingHom (V : PerfectCompleteValuation p O) (C : StrictLogChart p n S) (C' : StrictLogChart p n' S') (L : LogLift p C C')
    (j' : S' →+* WittVector p O) (τ' : Fin n' → O) (hL : IsLift V C' j' τ') :
    ∃ τ : Fin n → O, IsLift V C (j'.comp L.Φ) τ ∧
      V.v (∏ i, τ i ^ C.α i) = V.v (∏ l, τ' l ^ C'.α l) := by
  have hxi : ∀ i ∈ C.xs, ∃ w : WittVector p O, IsUnit w ∧
      j' (L.Φ (C.coord i)) = WittVector.teichmuller p (∏ l, τ' l ^ L.a i l) * w := by
    intro i hi
    obtain ⟨W, hW, he⟩ := exists_prod_pow_eq_teichmuller_mul_unit (fun l => j' (C'.coord l)) (L.a i) τ' (fun l hl => by
      have hl' : l ∈ C'.xs := by
        by_contra h
        exact hl (L.a_zero i l h)
      exact hL.1 l hl')
    have he' : ∏ l, j' (C'.coord l) ^ L.a i l = WittVector.teichmuller p (∏ l, τ' l ^ L.a i l) * W := he
    refine ⟨W * j' (L.u i), hW.mul ((L.u_unit i).map j'), ?_⟩
    rw [L.hx i hi, map_mul]
    simp only [map_prod, map_pow]
    rw [he', mul_assoc]
    simp only [map_prod, map_pow]
  set τ : Fin n → O := fun i => ∏ l, τ' l ^ L.a i l with hτ
  obtain ⟨W1, hW1, e1⟩ := exists_prod_pow_eq_teichmuller_mul_unit (fun i => j' (L.Φ (C.coord i))) C.α τ (fun i hi => hxi i (by
    by_contra h
    exact hi (C.α_zero i h)))
  obtain ⟨W2, hW2, e2⟩ := exists_prod_pow_eq_teichmuller_mul_unit (fun l => j' (C'.coord l)) C'.α τ' (fun l hl => hL.1 l (by
    by_contra h
    exact hl (C'.α_zero l h)))
  have e1' : ∏ i, j' (L.Φ (C.coord i)) ^ C.α i = WittVector.teichmuller p (∏ i, τ i ^ C.α i) * W1 := e1
  have e2' : ∏ l, j' (C'.coord l) ^ C'.α l = WittVector.teichmuller p (∏ l, τ' l ^ C'.α l) * W2 := e2
  have hπ := congrArg j' L.hπ
  simp only [map_prod, map_mul, map_pow] at hπ
  rw [e1', e2', mul_assoc] at hπ
  have hv := v_eq_of_teichmuller_mul_unit_eq V hW1 (hW2.mul (L.wπ_unit.map j')) hπ
  refine ⟨τ, ⟨fun i hi => hxi i hi, ?_, ?_⟩, hv⟩
  · intro h0
    rw [h0, map_zero] at hv
    exact hL.2.1 (V.eq_zero _ hv.symm)
  · rw [hv]
    exact hL.2.2

noncomputable def logCoordFactor (C : StrictLogChart p n S) (C' : StrictLogChart p n' S') (L : LogLift p C C') (j' : S' →+* WittVector p O)
    (J' : S' →+* MvPowerSeries (Fin n') (WittVector p O)) (i : Fin n) : MvPowerSeries (Fin n') (WittVector p O) :=
  (∏ l, (1 + X l) ^ L.a i l) * (algebraMap (WittVector p O) _ (Ring.inverse (j' (L.u i))) * J' (L.u i))

theorem constantCoeff_logCoordFactor (C : StrictLogChart p n S) (C' : StrictLogChart p n' S') (L : LogLift p C C')
    (j' : S' →+* WittVector p O) (J' : S' →+* MvPowerSeries (Fin n') (WittVector p O))
    (hJ' : IsFormalExpansionMap C' j' J') (i : Fin n) : constantCoeff (logCoordFactor C C' L j' J' i) = 1 := by
  have hu : IsUnit (j' (L.u i)) := (L.u_unit i).map j'
  rw [logCoordFactor, map_mul, map_mul, hJ'.1, map_prod]
  simp only [map_pow, map_add, map_one, constantCoeff_X, add_zero, one_pow,
    Finset.prod_const_one, one_mul, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, constantCoeff_C]
  exact Ring.inverse_mul_cancel _ hu

theorem formalExpansion_prod_coord_pow (C' : StrictLogChart p n' S') (j' : S' →+* WittVector p O)
    (J' : S' →+* MvPowerSeries (Fin n') (WittVector p O)) (hJ' : IsFormalExpansionMap C' j' J') (a : Fin n' → ℕ)
    (ha : ∀ l, l ∉ C'.xs → a l = 0) :
    J' (∏ l, C'.coord l ^ a l) = algebraMap (WittVector p O) _ (j' (∏ l, C'.coord l ^ a l)) * ∏ l, (1 + X l) ^ a l := by
  rw [map_prod, map_prod, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [map_pow, map_pow, map_pow]
  by_cases hl : l ∈ C'.xs
  · rw [hJ'.2 l, StrictLogChart.logFactor, if_pos hl, ← mul_pow]
    congr 1
    ring
  · rw [ha l hl, pow_zero, pow_zero, pow_zero, mul_one]

theorem formalExpansion_toRingHom_coord_eq_mul_logCoordFactor (C : StrictLogChart p n S) (C' : StrictLogChart p n' S') (L : LogLift p C C') (j' : S' →+* WittVector p O)
    (J' : S' →+* MvPowerSeries (Fin n') (WittVector p O)) (hJ' : IsFormalExpansionMap C' j' J') (i : Fin n) (hi : i ∈ C.xs) :
    J' (L.Φ (C.coord i)) = algebraMap (WittVector p O) _ (j' (L.Φ (C.coord i))) * logCoordFactor C C' L j' J' i := by
  have hu : IsUnit (j' (L.u i)) := (L.u_unit i).map j'
  have hc : algebraMap (WittVector p O) (MvPowerSeries (Fin n') (WittVector p O)) (j' (L.u i)) *
      algebraMap (WittVector p O) _ (Ring.inverse (j' (L.u i))) = 1 := by
    rw [← map_mul, Ring.mul_inverse_cancel _ hu, map_one]
  rw [L.hx i hi, map_mul, map_mul, map_mul, formalExpansion_prod_coord_pow C' j' J' hJ' (L.a i) (fun l hl => L.a_zero i l hl), logCoordFactor]
  linear_combination (-(algebraMap (WittVector p O) (MvPowerSeries (Fin n') (WittVector p O))
    (j' (∏ l, C'.coord l ^ L.a i l)) * (∏ l, (1 + X l) ^ L.a i l) * J' (L.u i))) * hc

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates
