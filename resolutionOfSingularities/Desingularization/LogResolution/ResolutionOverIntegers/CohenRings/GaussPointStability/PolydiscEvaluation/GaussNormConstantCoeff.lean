import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.TeichmullerUnitPow
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.CompletedChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.CompletionGaussNormConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.LaurentSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.PolydiscPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.VanishingOnBall
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
open scoped BigOperators
open NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O}

theorem gaussNorm_zero {n : ℕ} (Φ' : MvPowerSeries (Fin n) (WittVector p O)) : gaussNorm V Φ' 0 = 0 := by
  apply le_antisymm _ (by simp)
  apply csInf_le (OrderBot.bddBelow _)
  exact ⟨0, ⟨0, 0, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormMultiplicativity.isRestricted_zero V, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormMultiplicativity.isRestricted_zero V, by simp⟩, by simp⟩

noncomputable def constantCoeffAlgHom (n : ℕ) : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O :=
  { MvPowerSeries.constantCoeff with
    commutes' := fun r => by
      simp [← MvPowerSeries.c_eq_algebraMap, MvPowerSeries.constantCoeff_C] }

theorem isOpenUnitBallPoint_constantCoeffAlgHom (n : ℕ) : IsOpenUnitBallPoint V (fun _ : Fin n => (0 : O)) (constantCoeffAlgHom n) := by
  refine ⟨fun i => by simp, fun i => ?_⟩
  show MvPowerSeries.constantCoeff (MvPowerSeries.X i) = _
  rw [MvPowerSeries.constantCoeff_X, WittVector.teichmuller_zero]

theorem ballRadius_zero (n : ℕ) : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V (fun _ : Fin n => (0 : O)) = 0 := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius; simp

theorem gaussNorm_teichmuller_ne_zero {n : ℕ} (π₀ ρ : O) (h : MvPowerSeries (Fin n) (WittVector p O)) (hπ : V.v π₀ < 1)
    (hρ0 : ρ ≠ 0) (hρ1 : V.v ρ < 1) (hd : IsDistinguished V ((constantCoeffAlgHom n) (distinguishedPowerSeries π₀ h))) (hN : UntiltNormIsValuation V) (c : O) (hc : c ≠ 0) :
    gaussNorm V (rescaleByTeichmuller ρ (distinguishedPowerSeries π₀ h)) (algebraMap (WittVector p O) _ (WittVector.teichmuller p c)) ≠ 0 := by
  have h1 := untiltNorm_le_gaussNorm π₀ ρ h hπ hρ0 hρ1 (algebraMap (WittVector p O) _ (WittVector.teichmuller p c))
    (fun _ => 0) (constantCoeffAlgHom n) (isOpenUnitBallPoint_constantCoeffAlgHom n) (by rw [ballRadius_zero]; exact zero_le)
  rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, (hN _ hd).1,
    Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormMultiplicativity.rescaleByTeichmuller_algebraMap] at h1
  intro h0
  rw [h0] at h1
  exact hc (V.eq_zero _ (le_antisymm h1 zero_le))
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {F₀ : EquivariantBoundaryVariety k K 0} {N l : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'} {m : ℕ} {t : Fin m → k}
  {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t}

theorem toExtensionField_eq_zero_of_gaussNorm_eq_zero (S : PolydiscData V F₀ N X' P) (hGaussNormNeZeroOfLocal : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormNeZeroOfLocal V S.c.n S.c.S)
    (hstep : EqZeroOfUnitMulEqZeroInCompletion k) (hk : IsNoetherianRing k) (ρ : O) (hρ0 : ρ ≠ 0) (hρ1 : V.v ρ < 1) (a : S.c.A) (s : S.c.S)
    (hsa : Ideal.Quotient.mk _ s = S.c.fch.ι a)
    (hs : gaussNorm V (rescaleByTeichmuller ρ (distinguishedPowerSeries S.tiltUniformizer S.h)) (rescaleByTeichmuller ρ (S.J s)) = 0) : toExtensionField (K' := K') S.c a = 0 := by
  have hb := hGaussNormNeZeroOfLocal S.c.C S.j S.τ S.J ρ (isLift S) S.isFormalExpansionMap hρ0 hρ1 s
  rw [S.phi] at hb
  have hex : ∃ t, ¬ V.v (WittVector.constantCoeff (S.j t)) < 1 ∧ t * s ∈ Ideal.span {S.c.C.definingEquation p} := by
    by_contra hne
    push Not at hne
    exact hb (fun t ht hts => hne t (not_lt.mp ht) hts) hs
  obtain ⟨t, ht, hts⟩ := hex
  have h0 : Ideal.Quotient.mk _ t * S.c.fch.ι a = 0 := by
    rw [← hsa, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]; exact hts
  have ha := hstep hk K p O V F₀.π F₀.X S.c S.j S.τ (isLift S) a t ht h0
  simp [toExtensionField, ha]
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion
