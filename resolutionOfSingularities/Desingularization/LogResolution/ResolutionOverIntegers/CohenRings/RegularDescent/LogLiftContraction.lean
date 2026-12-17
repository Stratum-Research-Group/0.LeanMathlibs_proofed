import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FormalExpansionMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.BallPointsFromFormalExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistFunctoriality
universe u w w'

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

namespace FormallyEtaleTargets

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem mk_mem_span_singleton_iff_mem_sup_span (ξ x b : WittVector p O) :
    Ideal.Quotient.mk (Ideal.span {ξ}) x ∈ Ideal.span {Ideal.Quotient.mk (Ideal.span {ξ}) b} ↔
      x ∈ Ideal.span {b} ⊔ Ideal.span {ξ} := by
  have e : Ideal.span {Ideal.Quotient.mk (Ideal.span {ξ}) b} =
      (Ideal.span {b}).map (Ideal.Quotient.mk (Ideal.span {ξ})) := by
    rw [Ideal.map_span, Set.image_singleton]
  rw [e, Ideal.mem_quotient_iff_mem_sup]

end FormallyEtaleTargets

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FormallyEtaleTargets

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem logLiftContractsDistance (V : PerfectCompleteValuation p O) (n n' : ℕ) (S : Type w) (S' : Type w') [CommRing S] [CommRing S'] :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLiftContractsDistance V n n' S S' := by
  intro hAC C C' L j' jQ τ' τQ hL' hLQ hN hd
  have hξ : Ideal.span {(jQ.comp L.Φ) (C.definingEquation p)} = Ideal.span {jQ (C'.definingEquation p)} := by
    rw [RingHom.comp_apply, L.map_equation_eq_unit_mul, map_mul]
    exact Ideal.span_singleton_mul_left_unit (L.v_unit.map jQ) _
  refine ⟨?_, ?_⟩
  · obtain ⟨ϖ, hϖ1, hϖ⟩ := id hN
    refine ⟨ϖ, hϖ1, fun s => ?_⟩
    have h := hϖ (L.Φ s)
    simp only [RingHom.comp_apply] at h ⊢
    rw [← map_sub, mk_mem_span_singleton_iff_mem_sup_span] at h ⊢
    have hξ' : Ideal.span {jQ (L.Φ (C.definingEquation p))} = Ideal.span {jQ (C'.definingEquation p)} := hξ
    rw [hξ']
    exact h
  · obtain ⟨J', hJ'⟩ := (existsUniqueFormalExpansionMap n' S' C' j').1
    obtain ⟨J, hJ⟩ := (existsUniqueFormalExpansionMap n S C (j'.comp L.Φ)).1
    obtain ⟨ε, ψ, hψ, hspan, hmod⟩ := ballPointSurjective V n' S' hAC C' j' jQ τ' τQ J' hL' hLQ hJ' hN hd
    obtain ⟨-, E, hE0, hEt, -⟩ := logLiftFormalExpansionFunctorial V n n' S S' C C' L j' τ' J' J hL' hJ' hJ
    have hrad : ballRadius V ε = chartDistance V C' j' jQ := by
      rw [← (ballPointIsLiftWithDistEqRadius V n' S' C' j' τ' J' ε ψ hL' hJ' hψ).2]
      exact (UntiltNormEstimates.chartDistance_congr V C' j' jQ (ψ.toRingHom.comp J') hspan hmod).symm
    obtain ⟨c, hc, hcε⟩ := BallRadius.exists_valuation_eq_ballRadius V ε
    rw [← hrad, ← hc]
    unfold chartDistance
    apply Finset.sup_le
    intro i _
    rw [ChartEquationNorm.untiltNorm_eq_of_span_eq V hξ, ChartEquationNorm.untiltNorm_eq_of_span_eq V hξ]
    have hm : (jQ.comp L.Φ) (C.coord i) - (j'.comp L.Φ) (C.coord i) - j' (L.Φ (C.logFactor i)) * ψ (E i) ∈
        Ideal.span {jQ (C'.definingEquation p)} := by
      have h1 := hmod (L.Φ (C.coord i))
      have h2 : ψ (J' (L.Φ (C.coord i))) = j' (L.Φ (C.coord i)) + j' (L.Φ (C.logFactor i)) * ψ (E i) := by
        rw [hEt i, map_add, map_mul, AlgHom.commutes, AlgHom.commutes]
        simp only [Algebra.algebraMap_self, RingHom.id_apply]
      rw [h2] at h1
      simp only [RingHom.comp_apply]
      convert h1 using 1
      ring
    rw [ChartEquationNorm.untiltNorm_eq_of_sub_mem_span V hm]
    have hb := BallRadius.untiltNorm_mul_le V (jQ (C'.definingEquation p)) (j' (L.Φ (C.logFactor i))) (ψ (E i)) c
      (BallRadius.mem_span_of_isOpenUnitBallPoint V (E i) (hE0 i) ε ψ hψ c hcε)
    exact div_le_of_le_mul₀ bot_le bot_le (by rw [mul_comm (V.v c)]; exact hb)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
