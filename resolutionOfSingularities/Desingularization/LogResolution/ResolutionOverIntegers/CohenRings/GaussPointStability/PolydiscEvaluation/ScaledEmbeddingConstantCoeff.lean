import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.BallPointLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
open scoped BigOperators
open NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.ScaledEmbedding
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.TeichmullerMonomialLift
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] [FaithfulSMul k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {F₀ : EquivariantBoundaryVariety k K 0} {N l : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'} {m : ℕ} {t : Fin m → k}
  {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t}

theorem untiltNorm_zero (ξ : WittVector p O) : untiltNorm V ξ 0 = 0 := by
  apply le_antisymm _ (by simp)
  apply csInf_le (OrderBot.bddBelow _)
  exact ⟨0, by simp, by simp⟩

theorem isMove_self (S : PolydiscData V F₀ N X' P) (hP : P ∈ untiltTube X'.F X'.F.X) : IsMove (some N) X' P P false := by
  refine ⟨hP, hP, ?_, fun i => ⟨S.vb i, 1, S.tilt i, by simpa using S.tilt i, by simp⟩⟩
  dsimp only
  refine ⟨S.c, S.j, S.j, S.τ, S.τ, S.lift, S.lift, ⟨S.tiltUniformizer, v_tiltUniformizer_lt_one S, fun s => by simp⟩, ?_⟩
  simp only [Bool.false_eq_true, if_false]
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance
  exact Finset.sup_le fun i _ => by simp [untiltNorm_zero]

theorem constantCoeffAlgHom_scaledEmbedding (S : PolydiscData V F₀ N X' P) (g : MvPowerSeries (Fin S.c.n) (WittVector p O)) :
    constantCoeffAlgHom (S.c.n + l) (scaledEmbedding S.c.n l S.ρ g) = constantCoeffAlgHom S.c.n g := by
  have hb := isOpenUnitBallPoint_comp_scaledEmbedding V S.c.n l S.ρ (isOpenUnitBallPoint_constantCoeffAlgHom (p := p) (O := O) V (S.c.n + l))
  have h0 : (fun i : Fin S.c.n => S.ρ * (0 : Fin (S.c.n + l) → O) (Fin.castAdd l i)) = 0 := by
    funext i
    simp
  rw [h0] at hb
  have hu := ChartDistanceProperties.ballPointUnique V S.c.n 0 _ _ hb (isOpenUnitBallPoint_constantCoeffAlgHom V S.c.n)
  rw [← hu]
  rfl

theorem mk_teichmuller_one_eq_mk_constantCoeffAlgHom (ξ : WittVector p O) (n₀ : ℕ) (j : Fin l) :
    Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p ((1 : Oˣ) : O)) =
      Ideal.Quotient.mk (Ideal.span {ξ}) (constantCoeffAlgHom (n₀ + l) (1 + MvPowerSeries.X (Fin.natAdd n₀ j))) := by
  simp [constantCoeffAlgHom]

theorem isUnit_chartRingToQuotient_of_notMem (hac : MonicPolynomialsHaveRoots V) (hCy : UntiltFieldIsValued V) (S : PolydiscData V F₀ N X' P) (E : K' → LaurentPowerSeries p O S.c.n l)
    (hE : IsLaurentRepresentation S E) (hEv : ExistsEvalAtBallPoint S) (hRaL : S.chartRing ≤ laurentSubalgebra (k := k) S.c X'.v) {𝔭 : Ideal S.chartRing}
    (hc : IsCenter P (localizationAt S.chartRing 𝔭)) (b : S.chartRing) (hb : b ∉ 𝔭) : IsUnit (chartRingToQuotient hac S E hE hEv hRaL b) := by
  have hv1 : P.seminorm b = 1 := by
    have hU := NormalizedBlowupLocalization.isUnitIn_localizationAt hb
    obtain ⟨h1, h2⟩ := hc.2 b hU.1
    exact le_antisymm h1 (not_lt.1 fun h => (h2.1 h) hU)
  have hval := eval_eq_mk_laurentExpansion hCy S E hE hRaL P (((0 : Fin S.c.n → O), constantCoeffAlgHom S.c.n, fun _ => 1) : PolydiscPoint p O S.c.n l)
    (isOpenUnitBallPoint_constantCoeffAlgHom V S.c.n) (isPolydiscPointOf_basePoint S) (constantCoeffAlgHom (S.c.n + l)) (constantCoeffAlgHom_scaledEmbedding S) (mk_teichmuller_one_eq_mk_constantCoeffAlgHom P.ξ S.c.n) b
  have hs : Ideal.span {constantCoeffAlgHom (S.c.n + l) (scaledDistinguishedPowerSeries S)} = Ideal.span {P.ξ} := by
    rw [scaledDistinguishedPowerSeries, ← scaledEmbedding_distinguishedPowerSeries, constantCoeffAlgHom_scaledEmbedding]
    exact (isPolydiscPointOf_basePoint (l := l) S).1
  have h2 := seminorm_eq_untiltNorm hCy P _ hval hs
  rw [hv1] at h2
  have h3 : untiltNorm V (constantCoeffAlgHom (S.c.n + l) (scaledDistinguishedPowerSeries S)) (constantCoeffAlgHom (S.c.n + l) (laurentExpansion S.c.n l S.ρ (E b))) = 1 := by
    exact_mod_cast h2.symm
  exact isUnit_chartRingToQuotient_of_untiltNorm_eq_one hac S E hE hEv hRaL b h3
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.ScaledEmbedding
