import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.PolydiscPointsAndLaurentSeries
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.TeichmullerMonomialLift.UnitLiftOfMonomial
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.OpenUnitBallPoints
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.ScaledEmbedding
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydisc
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydiscSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.ScaledDistinguishedPowerSeries
open scoped BigOperators
open NNReal
section
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  [Algebra k (WittVector p O)]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0} {N l : ℕ} {X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'} {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K'}

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.scaledDistinguishedPowerSeries (S : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.PolydiscData V F₀ N X' P) : MvPowerSeries (Fin (S.c.n + l)) (WittVector p O) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries S.boundaryValue (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.scaledEmbedding S.c.n l S.ρ S.h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.v_boundaryValue_lt_one (S : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.PolydiscData V F₀ N X' P) : V.v S.boundaryValue < 1 := S.lift.2.1.2.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.isDistinguished_apply_distinguishedPowerSeries (S : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.PolydiscData V F₀ N X' P) {ε : Fin S.c.n → O}
    {ψ : MvPowerSeries (Fin S.c.n) (WittVector p O) →ₐ[WittVector p O] WittVector p O} (hq : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε ψ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries S.boundaryValue S.h)) := by
  have hlift : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V S.c.C S.j S.τ := S.lift.2.1
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V S.c.n S.c.S S.c.C _ S.τ
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.ballPointIsLiftAndChartDistEqRadius V S.c.n S.c.S S.c.C S.j S.τ S.J ε ψ hlift S.powerSeriesExt_compatible hq).1
  rw [RingHom.comp_apply, S.phi] at h1
  exact h1

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.HasEvalAtBallPoints (S : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.PolydiscData V F₀ N X' P) : Prop :=
  ∀ q : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.PolydiscPoint p O S.c.n l, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V q.1 q.2.1 → ∀ ξ : WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ →
    q.2.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries S.boundaryValue S.h) ∈ Ideal.span {ξ} →
      ∃ e : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) S.c X'.v →ₐ[k] _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.IsEvalAt V S.c S.J S.vb X'.v q ξ e.toRingHom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.exists_ringHom_toricChartRing_untiltField (hac : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (S : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.PolydiscData V F₀ N X' P) (E : K' → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.LaurentPowerSeries p O S.c.n l) (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.IsLaurentRepresentation S E)
    (hEv : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.HasEvalAtBallPoints S) (hRaL : S.toricChartRing ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) S.c X'.v)
    {ε' : Fin (S.c.n + l) → O}
    {ψ' : MvPowerSeries (Fin (S.c.n + l)) (WittVector p O) →ₐ[WittVector p O] WittVector p O}
    (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε' ψ') :
    ∃ e : S.toricChartRing →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V (ψ' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.scaledDistinguishedPowerSeries S)), ∀ a : S.toricChartRing,
      e a = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V (ψ' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.scaledDistinguishedPowerSeries S))) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V (ψ' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.scaledDistinguishedPowerSeries S))) (Ideal.Quotient.mk _ (ψ' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.laurentExpansion S.c.n l S.ρ (E a)))) := by
  have hx : ψ' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.scaledDistinguishedPowerSeries S) = (ψ'.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.scaledEmbedding S.c.n l S.ρ)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries S.boundaryValue S.h) := by
    rw [AlgHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.scaledEmbedding_distinguishedPowerSeries]
  rw [hx]
  have hb' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.isOpenUnitBallPoint_comp_scaledEmbedding V S.c.n l S.ρ hb
  have hξ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.isDistinguished_apply_distinguishedPowerSeries S hb'
  obtain ⟨γ, -, hγ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.exists_units_mk_teichmuller_eq_of_isOpenUnitBallPoint V hac hb hξ
  let q : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.PolydiscPoint p O S.c.n l := (fun i => S.ρ * ε' (Fin.castAdd l i), ψ'.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.scaledEmbedding S.c.n l S.ρ), γ)
  obtain ⟨e, he⟩ := hEv q hb' _ hξ (Ideal.mem_span_singleton_self _)
  refine ⟨e.toRingHom.comp (Subalgebra.inclusion hRaL).toRingHom, fun a => ?_⟩
  have h1 := hE a a.2 (hRaL a.2) q hb' _ hξ (Ideal.mem_span_singleton_self _) e.toRingHom he
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.mk_laurentValue_eq_mk_laurentExpansion S.c.n l S.ρ ψ' q (fun g => rfl) _ hγ (E a)
  show e.toRingHom ⟨a.1, hRaL a.2⟩ = _
  rw [h1, h2]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.mk_eq_zero_of_forall_isOpenUnitBallPoint (S : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.PolydiscData V F₀ N X' P) (f : MvPowerSeries (Fin (S.c.n + l)) (WittVector p O))
    (h : ∀ (ε' : Fin (S.c.n + l) → O)
      (ψ' : MvPowerSeries (Fin (S.c.n + l)) (WittVector p O) →ₐ[WittVector p O] WittVector p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε' ψ' →
      algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V (ψ' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.scaledDistinguishedPowerSeries S))) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V (ψ' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.scaledDistinguishedPowerSeries S))) (Ideal.Quotient.mk _ (ψ' f)) = 0) :
    Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.scaledDistinguishedPowerSeries S}) f = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.identityPrinciple V _ S.boundaryValue _ f (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.v_boundaryValue_lt_one S) fun ε' ψ' hb => ?_
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact IsFractionRing.injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V _) (by rw [h ε' ψ' hb, map_zero])

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.toricChartRingToQuotient (hac : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (S : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.PolydiscData V F₀ N X' P) (E : K' → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.LaurentPowerSeries p O S.c.n l) (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.IsLaurentRepresentation S E)
    (hEv : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.HasEvalAtBallPoints S) (hRaL : S.toricChartRing ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) S.c X'.v) :
    S.toricChartRing →+* (MvPowerSeries (Fin (S.c.n + l)) (WittVector p O) ⧸ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.scaledDistinguishedPowerSeries S}) where
  toFun a := Ideal.Quotient.mk _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.laurentExpansion S.c.n l S.ρ (E a))
  map_one' := by
    rw [← map_one (Ideal.Quotient.mk _), ← sub_eq_zero, ← map_sub]
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.mk_eq_zero_of_forall_isOpenUnitBallPoint S _ fun ε' ψ' hb => ?_
    obtain ⟨e, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.exists_ringHom_toricChartRing_untiltField hac S E hE hEv hRaL hb
    rw [map_sub, map_sub, map_sub, ← he 1, map_one, map_one, map_one, map_one, sub_self]
  map_mul' a b := by
    rw [← map_mul, ← sub_eq_zero, ← map_sub]
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.mk_eq_zero_of_forall_isOpenUnitBallPoint S _ fun ε' ψ' hb => ?_
    obtain ⟨e, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.exists_ringHom_toricChartRing_untiltField hac S E hE hEv hRaL hb
    rw [map_sub, map_sub, map_sub, map_mul, map_mul, map_mul, ← he (a * b), ← he a, ← he b, map_mul, sub_self]
  map_zero' := by
    rw [← map_zero (Ideal.Quotient.mk _), ← sub_eq_zero, ← map_sub]
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.mk_eq_zero_of_forall_isOpenUnitBallPoint S _ fun ε' ψ' hb => ?_
    obtain ⟨e, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.exists_ringHom_toricChartRing_untiltField hac S E hE hEv hRaL hb
    rw [map_sub, map_sub, map_sub, ← he 0, map_zero, map_zero, map_zero, map_zero, sub_self]
  map_add' a b := by
    rw [← map_add, ← sub_eq_zero, ← map_sub]
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.mk_eq_zero_of_forall_isOpenUnitBallPoint S _ fun ε' ψ' hb => ?_
    obtain ⟨e, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.exists_ringHom_toricChartRing_untiltField hac S E hE hEv hRaL hb
    rw [map_sub, map_sub, map_sub, map_add, map_add, map_add, ← he (a + b), ← he a, ← he b, map_add, sub_self]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.toricChartRingToQuotient_apply (hac : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (S : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.PolydiscData V F₀ N X' P) (E : K' → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.LaurentPowerSeries p O S.c.n l) (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.IsLaurentRepresentation S E)
    (hEv : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.HasEvalAtBallPoints S) (hRaL : S.toricChartRing ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) S.c X'.v) (a : S.toricChartRing) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.toricChartRingToQuotient hac S E hE hEv hRaL a = Ideal.Quotient.mk _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.laurentExpansion S.c.n l S.ρ (E a)) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.isUnit_toricChartRingToQuotient_of_untiltNorm_eq_one (hac : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (S : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.PolydiscData V F₀ N X' P) (E : K' → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.LaurentPowerSeries p O S.c.n l) (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.IsLaurentRepresentation S E)
    (hEv : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.HasEvalAtBallPoints S) (hRaL : S.toricChartRing ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) S.c X'.v) (b : S.toricChartRing)
    (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.scaledDistinguishedPowerSeries S))
      (MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.laurentExpansion S.c.n l S.ρ (E b))) = 1) :
    IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.toricChartRingToQuotient hac S E hE hEv hRaL b) := by
  obtain ⟨w, c, hw, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.powerSeriesQuotientDistinguishedIsLocal V _ S.boundaryValue _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.v_boundaryValue_lt_one S) hb
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.toricChartRingToQuotient_apply, he, map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _),
    zero_mul, add_zero]
  exact hw.map _
end

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.ScaledDistinguishedPowerSeries
