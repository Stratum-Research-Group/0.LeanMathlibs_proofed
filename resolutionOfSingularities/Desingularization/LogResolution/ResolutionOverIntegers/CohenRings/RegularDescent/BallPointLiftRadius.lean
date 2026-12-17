import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FormalExpansionDistinguished
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.ReductionWithLiftedGenerators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates

open NNReal MvPowerSeries Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ} {S : Type w} [CommRing S]

theorem ballPointIsLiftWithDistEqRadius_of_untiltNormIsValuation {V : PerfectCompleteValuation p O} (hN : UntiltNormIsValuation V) (hD : IsDistinguishedSubTeichmuller V) : BallPointIsLiftWithDistEqRadius V n S := by
  intro C j τ₀ J ε ψ hL hJ hψ
  have ht : ∀ i, (ψ.toRingHom.comp J) (C.coord i) = j (C.coord i) + j (C.logFactor i) * WittVector.teichmuller p (ε i) := by
    intro i
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [hJ.2 i, map_add, map_mul, ψ.commutes, ψ.commutes, hψ.2 i]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
  have hL' : IsLift V C (ψ.toRingHom.comp J) τ₀ := by
    refine ⟨fun i hi => ?_, hL.2⟩
    obtain ⟨w, hw, he⟩ := hL.1 i hi
    have hν : C.logFactor i = C.coord i := by simp [StrictLogChart.logFactor, hi]
    refine ⟨w * (1 + WittVector.teichmuller p (ε i)),
      hw.mul (CoordinatePower.isUnit_one_add_teichmuller V (ε i) (hψ.1 i)), ?_⟩
    rw [ht i, hν, he]
    ring
  refine ⟨hL', ?_⟩
  have hξ := liftEquationIsDistinguished_of_isDistinguishedSubTeichmuller (n := n) (S := S) hD C _ τ₀ hL'
  obtain ⟨htm, hmul, -, -, -, -, -, -, -, hunit, -⟩ := hN _ hξ
  unfold chartDistance ballRadius
  congr 1
  funext i
  have hne : untiltNorm V ((ψ.toRingHom.comp J) (C.definingEquation p)) (j (C.logFactor i)) ≠ 0 := by
    by_cases hi : i ∈ C.xs
    · obtain ⟨w, hw, he⟩ := hL.1 i hi
      have hν : C.logFactor i = C.coord i := by simp [StrictLogChart.logFactor, hi]
      rw [hν, he, hmul, htm, hunit w hw, mul_one]
      intro h0
      have hτ : τ₀ i = 0 := V.eq_zero _ h0
      apply hL.2.1
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (by rw [hτ]; exact zero_pow (by have := C.α_pos i hi; omega))
    · have hν : C.logFactor i = 1 := by simp [StrictLogChart.logFactor, hi]
      rw [hν, map_one, hunit 1 isUnit_one]
      exact one_ne_zero
  rw [ht i, add_sub_cancel_left, hmul, htm, mul_comm, mul_div_assoc, div_self hne, mul_one]

theorem untiltNorm_logFactor_pos (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    (C : StrictLogChart p n S) (j : S →+* WittVector p O) (τ₀ : Fin n → O) (hL : IsLift V C j τ₀) (i : Fin n) :
    0 < untiltNorm V ξ (j (C.logFactor i)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hunit, -⟩ := hN ξ hξ
  unfold StrictLogChart.logFactor
  split_ifs with hi
  · obtain ⟨w, hw, he⟩ := hL.1 i hi
    rw [he, UnitBallSurjectivity.untiltNorm_teichmuller_mul_of_isUnit hN hξ _ hw]
    have hne : τ₀ i ≠ 0 := by
      intro h0; apply hL.2.1
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [h0]; exact zero_pow (by have := C.α_pos i hi; omega)
    exact pos_iff_ne_zero.2 (fun h => hne (V.eq_zero _ h))
  · rw [map_one, hunit 1 isUnit_one]; exact zero_lt_one

theorem exists_lt_one_coord_sub_mem_span_definingEquation (V : PerfectCompleteValuation p O) (hS : SharpSurjective V) (hN : UntiltNormIsValuation V) (C : StrictLogChart p n S)
    (j j' : S →+* WittVector p O) (τ₀ : Fin n → O) (hL : IsLift V C j τ₀) (hξ : IsDistinguished V (j' (C.definingEquation p)))
    (hd : chartDistance V C j j' < 1) :
    ∃ ε : Fin n → O, (∀ i, V.v (ε i) < 1) ∧ ∀ i, j' (C.coord i) - (j (C.coord i) + j (C.logFactor i) *
      WittVector.teichmuller p (ε i)) ∈ Ideal.span {j' (C.definingEquation p)} := by
  obtain ⟨hT, hmul, -, -, -, -, hcong, hdiv, -, -, -⟩ := hN _ hξ
  have key : ∀ i, ∃ e : O, V.v e < 1 ∧ j' (C.coord i) - (j (C.coord i) + j (C.logFactor i) * WittVector.teichmuller p e) ∈
      Ideal.span {j' (C.definingEquation p)} := by
    intro i
    have hpos := untiltNorm_logFactor_pos V hN hξ C j τ₀ hL i
    have hi : untiltNorm V (j' (C.definingEquation p)) (j' (C.coord i) - j (C.coord i)) / untiltNorm V (j' (C.definingEquation p)) (j (C.logFactor i)) < 1 :=
      lt_of_le_of_lt (Finset.le_sup (f := fun i => untiltNorm V (j' (C.definingEquation p)) (j' (C.coord i) - j (C.coord i)) /
        untiltNorm V (j' (C.definingEquation p)) (j (C.logFactor i))) (Finset.mem_univ i)) hd
    have hlt := (div_lt_one hpos).1 hi
    obtain ⟨z, hz⟩ := hdiv _ _ hlt.le
    obtain ⟨e, he⟩ := hS _ hξ z
    refine ⟨e, ?_, ?_⟩
    · have h1 := hcong _ _ hz
      rw [hmul] at h1
      have h2 := hcong _ _ he
      rw [hT] at h2
      rw [← h2]
      by_contra hc
      rw [not_lt] at hc
      have : untiltNorm V (j' (C.definingEquation p)) (j (C.logFactor i)) ≤ untiltNorm V (j' (C.definingEquation p)) (j' (C.coord i) - j (C.coord i)) := by
        rw [h1]; exact le_mul_of_one_le_right zero_le hc
      exact absurd hlt (not_lt.2 this)
    · have : j' (C.coord i) - (j (C.coord i) + j (C.logFactor i) * WittVector.teichmuller p e) =
          (j' (C.coord i) - j (C.coord i) - j (C.logFactor i) * z) + j (C.logFactor i) * (z - WittVector.teichmuller p e) := by ring
      rw [this]
      exact Ideal.add_mem _ hz (Ideal.mul_mem_left _ _ he)
  choose ε hε1 hε2 using key
  exact ⟨ε, hε1, hε2⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates
