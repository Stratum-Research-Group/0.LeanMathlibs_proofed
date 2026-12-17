import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.ScaledEmbeddingConstantCoeff
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LocalizationRingHom
open scoped BigOperators
open NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.ScaledEmbedding
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.TeichmullerMonomialLift
universe u

theorem movesFormBallOverBase_of_polydiscPointIsClosedMove {k : Type u} [CommRing k] [IsLocalRing k] (hS : TubePointsHaveSetup k) (hEv : ExistsEvalAtPolydiscPoint k) (hR : ChartRingLeLaurentSubalgebra k) (hL : ExistsLaurentRepresentation k)
    (hOpenMovesArePolydiscPoints : OpenMovesArePolydiscPoints k) (hP : PolydiscPointIsClosedMove k) : MovesFormBallOverBase k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e₀ mt s₀ t₀ φ₀ hFrobeniusLiftBase hac hCy F₀ N l X' hb P R₁ hPt hR₁ hc
  classical
  obtain ⟨S⟩ := hS K K' p O V κ red e₀ mt s₀ t₀ φ₀ hFrobeniusLiftBase hac hCy F₀ N l X' hb P hPt
  obtain ⟨E, hE⟩ := hL K K' p O V κ red e₀ mt s₀ t₀ φ₀ hFrobeniusLiftBase hac hCy F₀ N l X' hb P hPt S
  have hRaL := hR K K' p O V κ red e₀ mt s₀ t₀ φ₀ hFrobeniusLiftBase hac hCy F₀ N l X' hb P hPt S
  have hEvS : ExistsEvalAtBallPoint S := hEv K K' p O V κ red e₀ mt s₀ t₀ φ₀ hFrobeniusLiftBase hac hCy F₀ N l X' hb P hPt S
  have hPtS := hP K K' p O V κ red e₀ mt s₀ t₀ φ₀ hFrobeniusLiftBase hac hCy F₀ N l X' hb P hPt S
  have hπ0 : S.tiltUniformizer ≠ 0 := S.lift.2.1.2.1
  have hN1 : 1 ≤ N := hb.1
  have hρ0 : S.ρ ≠ 0 := by
    intro h0
    have h1 := S.ρval
    rw [h0, V.v.map_zero] at h1
    exact hπ0 (V.eq_zero _ (pow_eq_zero_iff (by omega) |>.mp h1.symm))
  have hcen : R₁ ∈ spec S.chartRing := S.cen P (isMove_self S hPt) R₁ hR₁ hc
  obtain ⟨𝔭, h𝔭, rfl⟩ := hcen
  let q₀ : PolydiscPoint p O S.c.n l := ((0 : Fin S.c.n → O), constantCoeffAlgHom S.c.n, fun _ => 1)
  have hq₀ : IsOpenUnitBallPoint V q₀.1 q₀.2.1 := isOpenUnitBallPoint_constantCoeffAlgHom V S.c.n
  have hLP₀ : IsPolydiscPointOf S.c S.J S.tiltUniformizer S.h S.vb X'.v P q₀ := isPolydiscPointOf_basePoint S
  have hc₀ : ∀ g, constantCoeffAlgHom (S.c.n + l) (scaledEmbedding S.c.n l S.ρ g) = q₀.2.1 g := constantCoeffAlgHom_scaledEmbedding S
  have hγ₀ := mk_teichmuller_one_eq_mk_constantCoeffAlgHom (l := l) P.ξ S.c.n
  have hunit : ∀ b : S.chartRing, b ∉ 𝔭 → IsUnit (chartRingToQuotient hac S E hE hEvS hRaL b) := isUnit_chartRingToQuotient_of_notMem hac hCy S E hE hEvS hRaL hc
  obtain ⟨ι, hι⟩ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.exists_ringHom_localizationAt_of_isUnit h𝔭 (chartRingToQuotient hac S E hE hEvS hRaL) hunit
  have hC := fun Q q hq hPolydiscBasePoint ψ' hc' hγ' => correspondsToBallPoint_localizationAt hCy S E hE hRaL h𝔭 (chartRingToQuotient hac S E hE hEvS hRaL)
    (chartRingToQuotient_apply hac S E hE hEvS hRaL) hunit ι hι Q q hq hPolydiscBasePoint ψ' hc' hγ'
  refine ⟨S.c.n + l, S.tiltUniformizer, scaledEmbedding S.c.n l S.ρ S.h, ι, v_tiltUniformizer_lt_one S, ?_, ?_, ?_⟩
  · exact ⟨constantCoeffAlgHom (S.c.n + l), isOpenUnitBallPoint_constantCoeffAlgHom V _, hC P q₀ hq₀ hLP₀ _ hc₀ hγ₀⟩
  · intro Q hQ
    obtain ⟨q, hq, hr, hγ, hPolydiscBasePoint⟩ := hOpenMovesArePolydiscPoints K K' p O V κ red e₀ mt s₀ t₀ φ₀ hFrobeniusLiftBase hac hCy F₀ N l X' hb P hPt S Q hQ
    obtain ⟨ε', ψ', hψ', hc', hγ'⟩ := exists_isOpenUnitBallPoint_of_polydiscPoint V hac q hq hr hγ Q.dist
    exact ⟨ε', ψ', hψ', hC Q q hq hPolydiscBasePoint ψ' hc' hγ'⟩
  · intro ε' ψ' hψ'
    have hb' := isOpenUnitBallPoint_comp_scaledEmbedding V S.c.n l S.ρ hψ'
    have hξ := isDistinguished_apply_distinguishedPowerSeries S hb'
    obtain ⟨γ, hγ1, hγ2⟩ := exists_units_mk_teichmuller_eq_of_isOpenUnitBallPoint V hac hψ' hξ
    let q : PolydiscPoint p O S.c.n l := (fun i => S.ρ * ε' (Fin.castAdd l i), ψ'.comp (scaledEmbedding S.c.n l S.ρ), γ)
    have hrad : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V q.1 < V.v S.ρ := ballRadius_mul_lt V hρ0 _ (fun i => hψ'.1 _)
    obtain ⟨e, he⟩ := hEvS q hb' _ hξ (Ideal.mem_span_singleton_self _)
    obtain ⟨Q, hQξ, -, hPolydiscBasePoint, -, -, -, hop⟩ := hPtS q ⟨hb', hrad.le⟩ _ hξ rfl e he
    refine ⟨Q, Or.inr (hop hrad hγ1), hC Q q hb' hPolydiscBasePoint ψ' (fun g => rfl) ?_⟩
    rw [hQξ]
    exact hγ2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.ScaledEmbedding
