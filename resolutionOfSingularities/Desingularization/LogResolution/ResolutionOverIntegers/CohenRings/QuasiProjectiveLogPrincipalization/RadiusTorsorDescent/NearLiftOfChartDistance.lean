import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BoundaryVarietyAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BallIndependentOfChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.TeichmullerSpanTransition
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormEstimates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistFunctoriality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricExtensionAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.NearbyLifts end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.NearbyLifts
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.PointLiftDistance end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.PointLiftDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.NearLifts
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization 

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization  

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance MvPowerSeries NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.NearLifts.untiltNorm_unit_mul (V : PerfectCompleteValuation p O) {u : WittVector p O} (hu : IsUnit u) (ξ x : WittVector p O) :
    untiltNorm V (u * ξ) x = untiltNorm V ξ x := by
  unfold untiltNorm
  congr 2
  ext c
  simp only [Set.mem_ofPred_eq]
  have : Ideal.span ({WittVector.teichmuller p c, u * ξ} : Set (WittVector p O)) =
      Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) := by
    rw [Ideal.span_insert, Ideal.span_insert, Ideal.span_singleton_mul_left_unit hu]
  rw [this]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.NearLifts.isNear_comp_of_isOpenUnitBallPoint (V : PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j : S →+* WittVector p O)
    (J : S →+* MvPowerSeries (Fin n) (WittVector p O)) (hJ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap C j J) (ε : Fin n → O)
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) (hψ : IsOpenUnitBallPoint V ε ψ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j (ψ.toRingHom.comp J) := by
  obtain ⟨c, hc, hci⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.BallRadius.exists_valuation_eq_ballRadius V ε
  have hc1 : V.v c < 1 := by
    rw [hc]
    rcases isEmpty_or_nonempty (Fin n) with h | h
    · simp [ballRadius, Finset.univ_eq_empty]
    · exact (Finset.sup_lt_iff (by simp)).2 fun i _ => hψ.1 i
  refine ⟨c, hc1, fun s => ?_⟩
  have hf : MvPowerSeries.constantCoeff (J s - MvPowerSeries.C (j s)) = 0 := by
    simp [hJ.1 s]
  have hm := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.BallRadius.mem_span_of_isOpenUnitBallPoint V _ hf ε ψ hψ c hci
  have e : (ψ.toRingHom.comp J) s - j s = ψ (J s - MvPowerSeries.C (j s)) := by
    rw [map_sub, NewtonApproximation.map_C]; rfl
  have hm' := Ideal.mem_map_of_mem (Ideal.Quotient.mk (Ideal.span {(ψ.toRingHom.comp J) (C.definingEquation p)})) hm
  rw [Ideal.map_span, Set.image_singleton, ← e, map_sub] at hm'
  exact hm'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.NearLifts.exists_isLift_isNear_of_chartDistance_lt_sq (V : PerfectCompleteValuation p O) (hAC : MonicPolynomialsHaveRoots V) {n : ℕ} {S S' : Type u} [CommRing S] [CommRing S']
    (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (C' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S') (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p C C') (j' : S' →+* WittVector p O) (τ' : Fin n → O)
    (J' : S' →+* MvPowerSeries (Fin n) (WittVector p O)) (E : Fin n → MvPowerSeries (Fin n) (WittVector p O))
    (hl' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C' j' τ') (hJ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap C' j' J') (hE0 : ∀ i, constantCoeff (E i) = 0)
    (hE : ∀ i, J' (L.Φ (C.coord i)) = algebraMap (WittVector p O) _ (j' (L.Φ (C.coord i))) +
      algebraMap (WittVector p O) _ (j' (L.Φ (C.logFactor i))) * E i)
    (jQ : S →+* WittVector p O) (τQ : Fin n → O) (hlQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C jQ τQ) (hNear : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C (j'.comp L.Φ) jQ)
    (hd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C (j'.comp L.Φ) jQ < untiltNorm V (j' (C'.definingEquation p)) (jacobianDet E) ^ 2) :
    ∃ (jQ' : S' →+* WittVector p O) (τQ' : Fin n → O), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C' jQ' τQ' ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C' j' jQ' ∧
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C' j' jQ' * untiltNorm V (j' (C'.definingEquation p)) (jacobianDet E) ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C (j'.comp L.Φ) jQ ∧
      Ideal.span {jQ' (C'.definingEquation p)} = Ideal.span {jQ (C.definingEquation p)} ∧
      ∀ s, jQ' (L.Φ s) - jQ s ∈ Ideal.span {jQ (C.definingEquation p)} := by
  set j := j'.comp L.Φ with hj
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  have hm1 : untiltNorm V (j' (C'.definingEquation p)) (jacobianDet E) ≤ 1 :=
    NewtonApproximation.untiltNorm_le_one hN (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceBallPoints.liftEquationIsDistinguished V n S' C' j' τ' hl') _
  have hd1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C j jQ < 1 := lt_of_lt_of_le hd (pow_le_one₀ zero_le hm1)
  obtain ⟨J, hJ⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceBallPoints.existsUniqueFormalExpansionMap (p := p) (O := O) n S C j).1
  obtain ⟨⟨τ, hτ, -⟩, E₂, hE₂0, hE₂, hsub⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceBallPoints.logLiftFormalExpansionFunctorial V n S n S' C C' L j' τ' J' J hl' hJ' hJ
  obtain ⟨D, hD⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceBallPoints.jacobianDetIsIntrinsic V n S S' C C' L
  have hdet : jacobianDet E₂ = jacobianDet E := by
    rw [hD j' τ' J' E₂ hl' hJ' hE₂0 hE₂, hD j' τ' J' E hl' hJ' hE0 hE]
  obtain ⟨h, hh⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceBallPoints.formalExpansionEquationIsDistinguishedSeries V n S C j τ J hτ hJ
  obtain ⟨h', hh'⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceBallPoints.formalExpansionEquationIsDistinguishedSeries V n S' C' j' τ' J' hl' hJ'
  obtain ⟨ε, ψ, hψ, hspan, hcong⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceBallPoints.ballPointSurjective V n S hAC C j jQ τ τQ J hτ hlQ hJ hNear hd1
  obtain ⟨hlψ, hdψ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceBallPoints.ballPointIsLiftWithDistEqRadius V n S C j τ J ε ψ hτ hJ hψ
  have hdi := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceBallPoints.distIndependentOfLift V n S hAC C j j jQ (ψ.toRingHom.comp J) τ τ τQ τ hτ hτ hlQ hlψ
    (fun s => by simp) (fun s => by rw [← neg_sub]; exact (Ideal.neg_mem_iff _).2 (hcong s)) hNear hd1
  have hrad : ballRadius V ε = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C j jQ := hdψ.symm.trans hdi
  have hc0 : constantCoeff (distinguishedPowerSeries (∏ i, τ i ^ C.α i) h) = j' L.v * j' (C'.definingEquation p) := by
    rw [← hh, hJ.1, hj, RingHom.comp_apply, L.map_equation_eq_unit_mul, map_mul]
  have hmE : untiltNorm V (constantCoeff (distinguishedPowerSeries (∏ i, τ i ^ C.α i) h)) (jacobianDet E₂) =
      untiltNorm V (j' (C'.definingEquation p)) (jacobianDet E) := by
    rw [hc0, hdet, untiltNorm_unit_mul V (L.v_unit.map j')]
  have hsubst : subst E₂ (distinguishedPowerSeries (∏ i, τ i ^ C.α i) h) = J' L.v * distinguishedPowerSeries (∏ l, τ' l ^ C'.α l) h' := by
    rw [← hh, hsub, L.map_equation_eq_unit_mul, map_mul, hh']
  obtain ⟨ε', ψ', hψ', hrad', hspan', hcong'⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsBallPointOfDistLtJacobianSq V n hAC _ _ h h' (J' L.v) E₂ hτ.2.2
    hl'.2.2 hE₂0 (L.v_unit.map J') hsubst ε ψ hψ (by rw [hmE, hrad]; exact hd)
  obtain ⟨hlQ', hdQ'⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceBallPoints.ballPointIsLiftWithDistEqRadius V n S' C' j' τ' J' ε' ψ' hl' hJ' hψ'
  have hξ : IsDistinguished V (jQ (C.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceBallPoints.liftEquationIsDistinguished V n S C jQ τQ hlQ
  have hsp : Ideal.span {ψ (distinguishedPowerSeries (∏ i, τ i ^ C.α i) h)} = Ideal.span {jQ (C.definingEquation p)} := by
    rw [← hh]; exact hspan
  refine ⟨ψ'.toRingHom.comp J', τ', hlQ', isNear_comp_of_isOpenUnitBallPoint V C' j' J' hJ' ε' ψ' hψ', ?_, ?_, ?_⟩
  · rw [hdQ', ← hmE, ← hrad]; exact hrad'
  · rw [← hsp, ← hspan', ← hh']; rfl
  · intro s
    have ha : HasSubst E₂ := hasSubst_of_constantCoeff_zero hE₂0
    have hrad1 : ballRadius V ε < 1 := hrad ▸ hd1
    have hX : ∀ i, (ψ'.comp (substAlgHom (R := WittVector p O) ha)) (X i) = ψ' (E₂ i) := by
      intro i; rw [AlgHom.comp_apply, substAlgHom_X]
    have hle : ∀ i, V.v (ε i) ≤ ballRadius V ε := fun i =>
      Finset.le_sup (f := fun i => V.v (ε i)) (Finset.mem_univ i)
    have hc' : ∀ i, ψ' (E₂ i) - WittVector.teichmuller p (ε i) ∈ Ideal.span {jQ (C.definingEquation p)} :=
      fun i => hsp ▸ hcong' i
    have key := NewtonApproximation.sub_mem_span_of_sub_X_mem_span hN hξ (ψ'.comp (substAlgHom (R := WittVector p O) ha)) ψ hrad1
      (fun i => by rw [hX, NewtonApproximation.untiltNorm_eq_of_sub_mem_span hN hξ (hc' i), NewtonApproximation.untiltNorm_teichmuller hN hξ]; exact hle i)
      (fun i => by rw [hψ.2, NewtonApproximation.untiltNorm_teichmuller hN hξ]; exact hle i)
      (fun i => by rw [hX, hψ.2]; exact hc' i) (J s)
    have e1 : (ψ'.toRingHom.comp J') (L.Φ s) =
        (ψ'.comp (substAlgHom (R := WittVector p O) ha)) (J s) := by
      rw [AlgHom.comp_apply, substAlgHom_apply, hsub s]; rfl
    rw [e1]
    have := Ideal.sub_mem _ key (hcong s)
    convert this using 1
    ring

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.NearLifts
