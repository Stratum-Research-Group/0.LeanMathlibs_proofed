import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.OpenUnitBallPointsOfPolydisc
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.PolydiscEvaluation
open scoped BigOperators
open NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.ScaledEmbedding
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {F₀ : EquivariantBoundaryVariety k K 0} {N l : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'} {m : ℕ} {t : Fin m → k}
  {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t}

noncomputable abbrev scaledDistinguishedPowerSeries (S : PolydiscData V F₀ N X' P) : MvPowerSeries (Fin (S.c.n + l)) (WittVector p O) :=
  distinguishedPowerSeries S.tiltUniformizer (scaledEmbedding S.c.n l S.ρ S.h)

theorem v_tiltUniformizer_lt_one (S : PolydiscData V F₀ N X' P) : V.v S.tiltUniformizer < 1 := S.lift.2.1.2.2

theorem isDistinguished_apply_distinguishedPowerSeries (S : PolydiscData V F₀ N X' P) {ε : Fin S.c.n → O}
    {ψ : MvPowerSeries (Fin S.c.n) (WittVector p O) →ₐ[WittVector p O] WittVector p O} (hq : IsOpenUnitBallPoint V ε ψ) :
    IsDistinguished V (ψ (distinguishedPowerSeries S.tiltUniformizer S.h)) := by
  have hlift : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V S.c.C S.j S.τ := S.lift.2.1
  have h1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V S.c.n S.c.S S.c.C _ S.τ
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.ballPointIsLiftWithDistEqRadius V S.c.n S.c.S S.c.C S.j S.τ S.J ε ψ hlift S.isFormalExpansionMap hq).1
  rw [RingHom.comp_apply, S.phi] at h1
  exact h1

def ExistsEvalAtBallPoint (S : PolydiscData V F₀ N X' P) : Prop :=
  ∀ q : PolydiscPoint p O S.c.n l, IsOpenUnitBallPoint V q.1 q.2.1 → ∀ ξ : WittVector p O, IsDistinguished V ξ →
    q.2.1 (distinguishedPowerSeries S.tiltUniformizer S.h) ∈ Ideal.span {ξ} →
      ∃ e : laurentSubalgebra (k := k) S.c X'.v →+* UntiltField V ξ, IsEvalAt V S.c S.J S.vb X'.v q ξ e

theorem exists_ringHom_chartRing_untiltField (hac : MonicPolynomialsHaveRoots V) (S : PolydiscData V F₀ N X' P) (E : K' → LaurentPowerSeries p O S.c.n l) (hE : IsLaurentRepresentation S E)
    (hEv : ExistsEvalAtBallPoint S) (hRaL : S.chartRing ≤ laurentSubalgebra (k := k) S.c X'.v)
    {ε' : Fin (S.c.n + l) → O}
    {ψ' : MvPowerSeries (Fin (S.c.n + l)) (WittVector p O) →ₐ[WittVector p O] WittVector p O}
    (hb : IsOpenUnitBallPoint V ε' ψ') :
    ∃ e : S.chartRing →+* UntiltField V (ψ' (scaledDistinguishedPowerSeries S)), ∀ a : S.chartRing,
      e a = algebraMap (UntiltRing V (ψ' (scaledDistinguishedPowerSeries S))) (UntiltField V (ψ' (scaledDistinguishedPowerSeries S))) (Ideal.Quotient.mk _ (ψ' (laurentExpansion S.c.n l S.ρ (E a)))) := by
  have hx : ψ' (scaledDistinguishedPowerSeries S) = (ψ'.comp (scaledEmbedding S.c.n l S.ρ)) (distinguishedPowerSeries S.tiltUniformizer S.h) := by
    rw [AlgHom.comp_apply, scaledEmbedding_distinguishedPowerSeries]
  rw [hx]
  have hb' := isOpenUnitBallPoint_comp_scaledEmbedding V S.c.n l S.ρ hb
  have hξ := isDistinguished_apply_distinguishedPowerSeries S hb'
  obtain ⟨γ, -, hγ⟩ := exists_units_mk_teichmuller_eq_of_isOpenUnitBallPoint V hac hb hξ
  let q : PolydiscPoint p O S.c.n l := (fun i => S.ρ * ε' (Fin.castAdd l i), ψ'.comp (scaledEmbedding S.c.n l S.ρ), γ)
  obtain ⟨e, he⟩ := hEv q hb' _ hξ (Ideal.mem_span_singleton_self _)
  refine ⟨e.comp (Subalgebra.inclusion hRaL).toRingHom, fun a => ?_⟩
  have h1 := hE a a.2 (hRaL a.2) q hb' _ hξ (Ideal.mem_span_singleton_self _) e he
  have h2 := mk_evalLaurent_eq_mk_laurentExpansion S.c.n l S.ρ ψ' q (fun g => rfl) _ hγ (E a)
  show e ⟨a.1, hRaL a.2⟩ = _
  rw [h1, h2]

theorem mk_eq_zero_of_forall_isOpenUnitBallPoint (S : PolydiscData V F₀ N X' P) (f : MvPowerSeries (Fin (S.c.n + l)) (WittVector p O))
    (h : ∀ (ε' : Fin (S.c.n + l) → O)
      (ψ' : MvPowerSeries (Fin (S.c.n + l)) (WittVector p O) →ₐ[WittVector p O] WittVector p O), IsOpenUnitBallPoint V ε' ψ' →
      algebraMap (UntiltRing V (ψ' (scaledDistinguishedPowerSeries S))) (UntiltField V (ψ' (scaledDistinguishedPowerSeries S))) (Ideal.Quotient.mk _ (ψ' f)) = 0) :
    Ideal.Quotient.mk (Ideal.span {scaledDistinguishedPowerSeries S}) f = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.memSpanOfVanishesOnBall V _ S.tiltUniformizer _ f (v_tiltUniformizer_lt_one S) fun ε' ψ' hb => ?_
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact IsFractionRing.injective (UntiltRing V _) (UntiltField V _) (by rw [h ε' ψ' hb, map_zero])

noncomputable def chartRingToQuotient (hac : MonicPolynomialsHaveRoots V) (S : PolydiscData V F₀ N X' P) (E : K' → LaurentPowerSeries p O S.c.n l) (hE : IsLaurentRepresentation S E)
    (hEv : ExistsEvalAtBallPoint S) (hRaL : S.chartRing ≤ laurentSubalgebra (k := k) S.c X'.v) :
    S.chartRing →+* (MvPowerSeries (Fin (S.c.n + l)) (WittVector p O) ⧸ Ideal.span {scaledDistinguishedPowerSeries S}) where
  toFun a := Ideal.Quotient.mk _ (laurentExpansion S.c.n l S.ρ (E a))
  map_one' := by
    rw [← map_one (Ideal.Quotient.mk _), ← sub_eq_zero, ← map_sub]
    refine mk_eq_zero_of_forall_isOpenUnitBallPoint S _ fun ε' ψ' hb => ?_
    obtain ⟨e, he⟩ := exists_ringHom_chartRing_untiltField hac S E hE hEv hRaL hb
    rw [map_sub, map_sub, map_sub, ← he 1, map_one, map_one, map_one, map_one, sub_self]
  map_mul' a b := by
    rw [← map_mul, ← sub_eq_zero, ← map_sub]
    refine mk_eq_zero_of_forall_isOpenUnitBallPoint S _ fun ε' ψ' hb => ?_
    obtain ⟨e, he⟩ := exists_ringHom_chartRing_untiltField hac S E hE hEv hRaL hb
    rw [map_sub, map_sub, map_sub, map_mul, map_mul, map_mul, ← he (a * b), ← he a, ← he b, map_mul, sub_self]
  map_zero' := by
    rw [← map_zero (Ideal.Quotient.mk _), ← sub_eq_zero, ← map_sub]
    refine mk_eq_zero_of_forall_isOpenUnitBallPoint S _ fun ε' ψ' hb => ?_
    obtain ⟨e, he⟩ := exists_ringHom_chartRing_untiltField hac S E hE hEv hRaL hb
    rw [map_sub, map_sub, map_sub, ← he 0, map_zero, map_zero, map_zero, map_zero, sub_self]
  map_add' a b := by
    rw [← map_add, ← sub_eq_zero, ← map_sub]
    refine mk_eq_zero_of_forall_isOpenUnitBallPoint S _ fun ε' ψ' hb => ?_
    obtain ⟨e, he⟩ := exists_ringHom_chartRing_untiltField hac S E hE hEv hRaL hb
    rw [map_sub, map_sub, map_sub, map_add, map_add, map_add, ← he (a + b), ← he a, ← he b, map_add, sub_self]

theorem chartRingToQuotient_apply (hac : MonicPolynomialsHaveRoots V) (S : PolydiscData V F₀ N X' P) (E : K' → LaurentPowerSeries p O S.c.n l) (hE : IsLaurentRepresentation S E)
    (hEv : ExistsEvalAtBallPoint S) (hRaL : S.chartRing ≤ laurentSubalgebra (k := k) S.c X'.v) (a : S.chartRing) :
    chartRingToQuotient hac S E hE hEv hRaL a = Ideal.Quotient.mk _ (laurentExpansion S.c.n l S.ρ (E a)) := rfl

theorem isUnit_chartRingToQuotient_of_untiltNorm_eq_one (hac : MonicPolynomialsHaveRoots V) (S : PolydiscData V F₀ N X' P) (E : K' → LaurentPowerSeries p O S.c.n l) (hE : IsLaurentRepresentation S E)
    (hEv : ExistsEvalAtBallPoint S) (hRaL : S.chartRing ≤ laurentSubalgebra (k := k) S.c X'.v) (b : S.chartRing)
    (hb : untiltNorm V (MvPowerSeries.constantCoeff (scaledDistinguishedPowerSeries S))
      (MvPowerSeries.constantCoeff (laurentExpansion S.c.n l S.ρ (E b))) = 1) :
    IsUnit (chartRingToQuotient hac S E hE hEv hRaL b) := by
  obtain ⟨w, c, hw, he⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.powerSeriesQuotientDistinguishedIsLocal V _ S.tiltUniformizer _ _ (v_tiltUniformizer_lt_one S) hb
  rw [chartRingToQuotient_apply, he, map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _),
    zero_mul, add_zero]
  exact hw.map _
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.ScaledEmbedding
