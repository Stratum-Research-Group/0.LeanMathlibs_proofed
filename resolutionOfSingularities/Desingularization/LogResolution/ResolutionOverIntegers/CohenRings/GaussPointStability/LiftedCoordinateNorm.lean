import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.CoordinateMonomials
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SaturatedMonomialAlgebra
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open NNReal
universe u w

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O}
variable {n : ℕ} {S : Type w} [CommRing S]

theorem exists_isUnit_map_prod_pow_eq_mul {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {j : S →+* WittVector p O} {τ : Fin n → O}
    (hl : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ) (a : Fin n → ℕ)
    (ha : ∀ i, i ∉ C.xs → a i = 0) :
    ∃ W : WittVector p O, IsUnit W ∧
      j (∏ i, C.coord i ^ a i) = WittVector.teichmuller p (∏ i, τ i ^ a i) * W := by
  classical
  let wf : Fin n → WittVector p O :=
    fun i => if h : i ∈ C.xs then Classical.choose (hl.1 i h) else 1
  have hwu : ∀ i, IsUnit (wf i) := by
    intro i
    by_cases h : i ∈ C.xs
    · simp only [wf, dif_pos h]; exact (Classical.choose_spec (hl.1 i h)).1
    · simp only [wf, dif_neg h]; exact isUnit_one
  have hwe : ∀ i, j (C.coord i) ^ a i =
      WittVector.teichmuller p (τ i) ^ a i * wf i ^ a i := by
    intro i
    by_cases h : i ∈ C.xs
    · have e := (Classical.choose_spec (hl.1 i h)).2
      simp only [wf, dif_pos h]
      calc j (C.coord i) ^ a i
          = (WittVector.teichmuller p (τ i) * Classical.choose (hl.1 i h)) ^ a i :=
            congrArg (· ^ a i) e
        _ = _ := mul_pow _ _ _
    · rw [ha i h, pow_zero, pow_zero, pow_zero, one_mul]
  refine ⟨∏ i, wf i ^ a i, ?_, ?_⟩
  · let u : (WittVector p O)ˣ := ∏ i, (hwu i).unit ^ a i
    have hu : (u : WittVector p O) = ∏ i, wf i ^ a i := by
      simp only [u, Units.coe_prod, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
    rw [← hu]; exact u.isUnit
  · rw [map_prod, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, map_pow, hwe i]

theorem ne_zero_of_isLift_of_mem_logCoords {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {j : S →+* WittVector p O} {τ : Fin n → O}
    (hl : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ) {i : Fin n}
    (hi : i ∈ C.xs) : τ i ≠ 0 := by
  intro h0
  apply hl.2.1
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [h0, zero_pow (Nat.one_le_iff_ne_zero.mp (C.α_pos i hi))]

theorem valuation_pos_of_isLift_of_mem_logCoords {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {j : S →+* WittVector p O} {τ : Fin n → O}
    (hl : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ) {i : Fin n}
    (hi : i ∈ C.xs) : 0 < V.v (τ i) :=
  pos_iff_ne_zero.2 fun h => ne_zero_of_isLift_of_mem_logCoords hl hi (V.eq_zero _ h)

variable (hN : UntiltNormIsValuation V)
include hN

theorem untiltNorm_lift_coord {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S}
    {j : S →+* WittVector p O} {τ : Fin n → O}
    (hl : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ) {i : Fin n} (hi : i ∈ C.xs) :
    untiltNorm V ξ (j (C.coord i)) = V.v (τ i) := by
  obtain ⟨w, hw, e⟩ := hl.1 i hi
  rw [e]; exact UnitBallSurjectivity.untiltNorm_teichmuller_mul_of_isUnit hN hξ (τ i) hw

theorem untiltNorm_lift_prod_coord_pow {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S}
    {j : S →+* WittVector p O} {τ : Fin n → O}
    (hl : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ) (a : Fin n → ℕ) (ha : ∀ i, i ∉ C.xs → a i = 0) :
    untiltNorm V ξ (j (∏ i, C.coord i ^ a i)) = ∏ i, V.v (τ i) ^ a i := by
  obtain ⟨W, hW, e⟩ := exists_isUnit_map_prod_pow_eq_mul hl a ha
  rw [e, UnitBallSurjectivity.untiltNorm_teichmuller_mul_of_isUnit hN hξ _ hW, map_prod]
  exact Finset.prod_congr rfl fun i _ => map_pow _ _ _

theorem untiltNorm_sub_lt_and_valuation_eq_of_chartDistance_lt_one {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {j j' : S →+* WittVector p O} {τ τ' : Fin n → O}
    (hl : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ)
    (hl' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j' τ') {ξ' : WittVector p O} (hξ' : IsDistinguished V ξ')
    (hζ : j' (C.definingEquation p) ∈ Ideal.span {ξ'})
    (hd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C j j' < 1) {i : Fin n} (hi : i ∈ C.xs) :
    untiltNorm V ξ' (j' (C.coord i) - j (C.coord i)) < V.v (τ i) ∧ V.v (τ' i) = V.v (τ i) := by
  classical
  have hterm : untiltNorm V (j' (C.definingEquation p)) (j' (C.coord i) - j (C.coord i)) /
      untiltNorm V (j' (C.definingEquation p)) (j (C.logFactor i)) < 1 :=
    (Finset.sup_lt_iff (show (⊥ : ℝ≥0) < 1 from zero_lt_one)).1 hd i (Finset.mem_univ i)
  have hν : C.logFactor i = C.coord i := by unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.logFactor; rw [if_pos hi]
  rw [hν] at hterm
  have h1 : untiltNorm V ξ' (j (C.coord i)) = V.v (τ i) := untiltNorm_lift_coord hN hξ' hl hi
  have hpos : 0 < untiltNorm V (j' (C.definingEquation p)) (j (C.coord i)) :=
    lt_of_lt_of_le (h1 ▸ valuation_pos_of_isLift_of_mem_logCoords hl hi) (untiltNorm_le_of_mem_span_singleton hζ _)
  have hup : untiltNorm V (j' (C.definingEquation p)) (j (C.coord i)) ≤ V.v (τ i) := by
    obtain ⟨w, -, e⟩ := hl.1 i hi
    apply BallRadius.untiltNorm_le_of_mem_span V
    rw [e]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
  have hD : untiltNorm V ξ' (j' (C.coord i) - j (C.coord i)) < V.v (τ i) :=
    lt_of_le_of_lt (untiltNorm_le_of_mem_span_singleton hζ _) (lt_of_lt_of_le ((div_lt_one hpos).1 hterm) hup)
  refine ⟨hD, ?_⟩
  have e : j' (C.coord i) = j (C.coord i) + (j' (C.coord i) - j (C.coord i)) := by ring
  have h2 := untiltNorm_add_eq_of_lt hN hξ' (j (C.coord i)) (j' (C.coord i) - j (C.coord i)) (h1 ▸ hD)
  rw [← e, h1, untiltNorm_lift_coord hN hξ' hl' hi] at h2
  exact h2
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SaturatedMonomialAlgebra
