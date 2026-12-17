import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.PolydiscPointsAndLaurentSeries
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.MoveAndBallConditions
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.BallPointOfLocalization
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.LaurentExpansionEvaluation
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.OpenUnitBallPoints
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.QuotientUnits
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.ScaledDistinguishedPowerSeries
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.ScaledEmbedding
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydisc
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydiscSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LocalizationRingHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.BallOfMovesWithBound
open scoped BigOperators
open NNReal
section
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.movesFormBallWithBound_of_polydiscPointToClosedMove {k : Type u} [CommRing k] (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.PolydiscDataNonempty k) (hEv : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.ExistsEvalAtBallPoint k) (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.ToricChartLeLaurentSubalgebra k) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.ExistsLaurentRepresentation k)
    (hMO : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.OpenMovesArePolydiscPoints k) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.PolydiscPointToClosedMove k) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.MovesFormBallWithBound k := by
  intro hloc K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V _ hac hCy F₀ N l X' hp hb P R₁ hPt hR₁ hc
  classical
  obtain ⟨S⟩ := hS hloc K K' p O V hac hCy F₀ N l X' hp hb P hPt
  obtain ⟨E, hE⟩ := hL hloc K K' p O V hac hCy F₀ N l X' hp hb P hPt S
  have hRaL := hR hloc K K' p O V hac hCy F₀ N l X' hp hb P hPt S
  have hEvS : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.HasEvalAtBallPoints S := hEv hloc K K' p O V hac hCy F₀ N l X' hp hb P hPt S
  have hPtS := hP hloc K K' p O V hac hCy F₀ N l X' hp hb P hPt S
  have hπ0 : S.boundaryValue ≠ 0 := S.lift.2.1.2.1
  have hN1 : 1 ≤ N := hb.1
  have hρ0 : S.ρ ≠ 0 := by
    intro h0
    have h1 := S.ρval
    rw [h0, V.v.map_zero] at h1
    exact hπ0 (V.eq_zero _ (pow_eq_zero_iff (by omega) |>.mp h1.symm))
  have hcen : R₁ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec S.toricChartRing := S.cen P (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.isMove_self S hPt) R₁ hR₁ hc
  obtain ⟨𝔭, h𝔭, rfl⟩ := hcen
  let q₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.PolydiscPoint p O S.c.n l := ((0 : Fin S.c.n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.constantCoeffAlgHom S.c.n, fun _ => 1)
  have hq₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V q₀.1 q₀.2.1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.isOpenUnitBallPoint_constantCoeffAlgHom V S.c.n
  have hLP₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.CorrespondsToPolydiscPoint S.c S.J S.boundaryValue S.h S.vb X'.v P q₀ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.correspondsToPolydiscPoint_basePoint S
  have hc₀ : ∀ g, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.constantCoeffAlgHom (S.c.n + l) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.scaledEmbedding S.c.n l S.ρ g) = q₀.2.1 g := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.constantCoeffAlgHom_scaledEmbedding S
  have hγ₀ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.mk_teichmuller_one_eq_mk_constantCoeffAlgHom (l := l) P.ξ S.c.n
  have hunit : ∀ b : S.toricChartRing, b ∉ 𝔭 → IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.toricChartRingToQuotient hac S E hE hEvS hRaL b) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.isUnit_toricChartRingToQuotient_of_notMem hac hCy S E hE hEvS hRaL hc
  obtain ⟨ι, hι⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.exists_ringHom_localizationAt_of_isUnit h𝔭 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.toricChartRingToQuotient hac S E hE hEvS hRaL) hunit
  have hC := fun Q q hq hLP ψ' hc' hγ' => _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.correspondsToBallPoint_localizationAt hCy S E hE hRaL h𝔭 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.toricChartRingToQuotient hac S E hE hEvS hRaL)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.toricChartRingToQuotient_apply hac S E hE hEvS hRaL) hunit ι hι Q q hq hLP ψ' hc' hγ'
  refine ⟨S.c.n + l, S.boundaryValue, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.scaledEmbedding S.c.n l S.ρ S.h, ι, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.v_boundaryValue_lt_one S, ?_, ?_, ?_⟩
  · exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.constantCoeffAlgHom (S.c.n + l), _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.isOpenUnitBallPoint_constantCoeffAlgHom V _, hC P q₀ hq₀ hLP₀ _ hc₀ hγ₀⟩
  · intro Q hQ
    obtain ⟨q, hq, hr, hγ, hLP⟩ := hMO hloc K K' p O V hac hCy F₀ N l X' hp hb P hPt S Q hQ
    obtain ⟨ε', ψ', hψ', hc', hγ'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.exists_isOpenUnitBallPoint_of_polydiscPoint V hac q hq hr hγ Q.dist
    exact ⟨ε', ψ', hψ', hC Q q hq hLP ψ' hc' hγ'⟩
  · intro ε' ψ' hψ'
    have hb' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.isOpenUnitBallPoint_comp_scaledEmbedding V S.c.n l S.ρ hψ'
    have hξ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.isDistinguished_apply_distinguishedPowerSeries S hb'
    obtain ⟨γ, hγ1, hγ2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.exists_units_mk_teichmuller_eq_of_isOpenUnitBallPoint V hac hψ' hξ
    let q : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.PolydiscPoint p O S.c.n l := (fun i => S.ρ * ε' (Fin.castAdd l i), ψ'.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.scaledEmbedding S.c.n l S.ρ), γ)
    have hrad : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V q.1 < V.v S.ρ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.ballRadius_mul_lt V hρ0 _ (fun i => hψ'.1 _)
    obtain ⟨e, he⟩ := hEvS q hb' _ hξ (Ideal.mem_span_singleton_self _)
    obtain ⟨Q, hQξ, -, hLP, -, -, -, hop⟩ := hPtS q ⟨hb', hrad.le⟩ _ hξ rfl e he
    refine ⟨Q, Or.inr (hop hrad hγ1), hC Q q hb' hLP ψ' (fun g => rfl) ?_⟩
    rw [hQξ]
    exact hγ2

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.BallOfMovesWithBound
