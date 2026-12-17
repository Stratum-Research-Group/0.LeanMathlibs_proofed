import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.ChartUntiltNormEstimates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.LogLiftTaylorEstimate
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.ChartRefinement
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition
open Desingularization.LogResolution.ExistenceOfResolution.Denominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal

universe u w w₁ w₂

namespace ChartDistanceEstimates
open Desingularization.LogResolution.ExistenceOfResolution.Denominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates 

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n₁ n'' : ℕ} {S₁ : Type w₁} {S'' : Type w} [CommRing S₁] [CommRing S'']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartDistanceEstimates.untiltNorm_refinementCoordFactor_mul_le (V : PerfectCompleteValuation p O) {C₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n₁ S₁} {C'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n'' S''} (ι : S₁ →+* S'') (e : Fin n'' ≃ Fin n₁)
    (N : ℕ) (j'' : S'' →+* WittVector p O) (τ₁ : Fin n₁ → O) (ϖ : O) (hj₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C₁ (j''.comp ι) τ₁)
    (hτ₁ : V.v (∏ m, τ₁ m ^ C₁.α m) = V.v ϖ) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (l : Fin n'') :
    untiltNorm V ξ (j'' (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.refinementCoordFactor (C₁ := C₁) (C'' := C'') ι e l) * j'' (ι (∏ m, C₁.coord m ^ (N * C₁.α m)))) ≤
      V.v ϖ ^ N := by
  obtain ⟨hTm, hmul, -, -, -, hle1, -, -, -, hunit, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ
  obtain ⟨W, hW⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftExists.exists_unit_map_monomial_pow_eq_teichmuller_mul V C₁ N (j''.comp ι) τ₁ hj₁
  rw [RingHom.comp_apply] at hW
  rw [hmul, hW, hmul, hTm, hunit _ W.isUnit, mul_one, map_pow, hτ₁]
  exact mul_le_of_le_one_left zero_le (hle1 _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartDistanceEstimates.chartDistance_le_of_coord_eq_add (V : PerfectCompleteValuation p O) (C'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n'' S'') (j'' jbb : S'' →+* WittVector p O) (R : Fin n'' → WittVector p O)
    (b : Fin n'' → O) (c : ℝ≥0) (hRel : ∀ l, jbb (C''.coord l) = j'' (C''.coord l) + j'' (C''.logFactor l) * (R l * WittVector.teichmuller p (b l)))
    (hξ : IsDistinguished V (jbb (C''.definingEquation p))) (hR : ∀ l, untiltNorm V (jbb (C''.definingEquation p)) (R l) ≤ c) (hb : ∀ l, V.v (b l) ≤ 1) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C'' j'' jbb ≤ c := by
  obtain ⟨hTm, hmul, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance
  refine Finset.sup_le fun l _ => ?_
  rw [hRel l, add_sub_cancel_left, hmul, hmul, hTm]
  rcases eq_or_ne (untiltNorm V (jbb (C''.definingEquation p)) (j'' (C''.logFactor l))) 0 with h0 | h0
  · rw [h0]; simp
  · rw [mul_div_cancel_left₀ _ h0]
    exact (mul_le_mul' (hR l) (hb l)).trans (le_of_eq (mul_one c))

end ChartDistanceEstimates

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartDistanceEstimates

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.chartMoveComparison_of_logLiftTaylorEstimate {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (V : PerfectCompleteValuation p O) (n₁ n₂ n'' : ℕ) (S₁ : Type w₁) (S₂ : Type w₂) (S'' : Type w) [CommRing S₁] [CommRing S₂]
    [CommRing S''] (hCM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.LogLiftTaylorEstimate V n₂ n'' S₂ S'') : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartMoveComparison V n₁ n₂ n'' S₁ S₂ S'' := by
  intro hac C₁ C₂ C'' ι e hR Ψ D hD N j'' jbb jP₂ jb' j₂Q jb τ'' τb τ₂ τ₂Q β β' ϖ h'' Y hN hj'' hD'' hjP₂ hP₂
    hY hH hϖ τ₁ hj₁ hτ₁ hcc hβ hβ' hmb hmb' hDb' hjbb hDbb hbbι hIsNear hj₂Q hQ
  have hϖ1 : V.v ϖ < 1 := hϖ ▸ hj''.2.2
  have hϖN : V.v ϖ ^ N < 1 := pow_lt_one₀ zero_le hϖ1 (by omega)
  have hv1 : V.v ϖ ^ (N + 1) < 1 := pow_lt_one₀ zero_le hϖ1 (by omega)
  obtain ⟨⟨J, hJ⟩, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap (p := p) (O := O) n'' S'' C'' j''
  have hRel : ∀ l, jbb (C''.coord l) = j'' (C''.coord l) + j'' (C''.logFactor l) *
      (j'' (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.refinementCoordFactor (C₁ := C₁) (C'' := C'') ι e l) * j'' (ι (∏ m, C₁.coord m ^ (N * C₁.α m))) * WittVector.teichmuller p (β (e l))) :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartDistanceEstimates.coord_eq_add_logFactor_mul_of_isMoveLift hR V N j'' jbb jb β hmb hbbι
  have hdvbb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C'' j'' jbb ≤ V.v ϖ ^ N :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartDistanceEstimates.chartDistance_le_of_coord_eq_add V C'' j'' jbb _ (fun l => β (e l)) _ hRel hDbb (fun l => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartDistanceEstimates.untiltNorm_refinementCoordFactor_mul_le V ι e N j'' τ₁ ϖ hj₁ hτ₁ hDbb l)
      (fun l => hβ _)
  obtain ⟨ε, ψ, hBall, hspan, hcong⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.ballPointSurjective V n'' S'' hac C'' j'' jbb τ'' τb J hj'' hjbb hJ hIsNear (hdvbb.trans_lt hϖN)
  obtain ⟨hLψ, hdvψ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.ballPointIsLiftWithDistEqRadius V n'' S'' C'' j'' τ'' J ε ψ hj'' hJ hBall
  have hDψ : IsDistinguished V (ψ (J (C''.definingEquation p))) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V n'' S'' C'' _ τ'' hLψ
  have hsp : Ideal.span {jbb (C''.definingEquation p)} = Ideal.span {ψ (J (C''.definingEquation p))} := hspan.symm
  have hcong' : ∀ s, jbb s - ψ (J s) ∈ Ideal.span {ψ (J (C''.definingEquation p))} := fun s => hsp ▸ hcong s
  have hε := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartDistanceEstimates.teichmuller_sub_mem_span_of_isOpenUnitBallPoint V C'' j'' jbb τ'' hj'' _ hRel J hJ ε ψ hBall hDψ hcong'
  have hRψ := fun l => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartDistanceEstimates.untiltNorm_refinementCoordFactor_mul_le V (C'' := C'') ι e N j'' τ₁ ϖ hj₁ hτ₁ hDψ l
  have hrad : ballRadius V ε ≤ V.v ϖ ^ N := by
    obtain ⟨hTm, hmul, -, -, -, -, hcongr, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hDψ
    unfold ballRadius
    refine Finset.sup_le fun l _ => ?_
    rw [← hTm, hcongr _ _ (hε l), hmul, hTm]
    exact (mul_le_mul' (hRψ l) (hβ _)).trans (le_of_eq (mul_one _))
  have hSCψb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C'' (ψ.toRingHom.comp J) jbb := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartDistanceEstimates.isNear_of_sub_mem_span (j := ψ.toRingHom.comp J) (j' := jbb) hcong
  have hSCψ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C'' j'' (ψ.toRingHom.comp J) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftAdditive.isNear_trans hIsNear (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.isNear_symm hDψ hDbb hSCψb)
  have hdvψ1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C'' j'' (ψ.toRingHom.comp J) < 1 := by rw [hdvψ]; exact hrad.trans_lt hϖN
  have hF : untiltNorm V (ψ (J (C''.definingEquation p))) (j'' (C''.definingEquation p)) ≤ V.v ϖ ^ (N + 1) := by
    have h := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltNormLeBoundaryValueMulDist V n'' S'' (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap _ _) hac C'' j'' _ τ'' τ'' hj'' hLψ hSCψ hdvψ1
    rw [hdvψ, ← hϖ] at h
    refine h.trans ?_
    rw [pow_succ']
    exact mul_le_mul' le_rfl hrad
  obtain ⟨τ₂', hL₂', hτ₂'⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.FormalExpansionFunctoriality.exists_isLift_comp_toRingHom V C₂ C'' Ψ j'' τ'' hj''
  have hϖ₂ : V.v (∏ i, τ₂' i ^ C₂.α i) = V.v ϖ := hτ₂'.trans hϖ.symm
  obtain ⟨jm, hmm, hLm, hDm, hSCm, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.moveLiftExists V n₂ S₂ hac C₂ N (j''.comp Ψ.Φ) τ₂' β' hN hL₂' hβ'
  have hspP : Ideal.span {(j''.comp Ψ.Φ) (C₂.definingEquation p)} = Ideal.span {j'' (C''.definingEquation p)} := by
    rw [RingHom.comp_apply, Ψ.map_equation_eq_unit_mul, map_mul]
    exact Ideal.span_singleton_mul_left_unit (Ψ.v_unit.map j'') _
  obtain ⟨hSC1, hdv1, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.moveIndependentOfLiftAndModulus V n₂ S₂ hac C₂ N (l := 0) (j''.comp Ψ.Φ) jP₂ jm jb' τ₂' τ₂ β' β' ϖ
    Fin.elim0 hN hL₂' hjP₂ (fun s => by rw [hspP]; exact hP₂ s) hβ' (fun i => by simp) hϖ₂.symm hmm hmb'
    hDm hDb'
  rw [hϖ₂] at hdv1
  obtain ⟨τ₃, hL₃, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.FormalExpansionFunctoriality.exists_isLift_comp_toRingHom V C₂ C'' Ψ (ψ.toRingHom.comp J) τ'' hLψ
  have hspq : Ideal.span {((ψ.toRingHom.comp J).comp Ψ.Φ) (C₂.definingEquation p)} = Ideal.span {ψ (J (C''.definingEquation p))} := by
    rw [RingHom.comp_apply, Ψ.map_equation_eq_unit_mul, map_mul]
    exact Ideal.span_singleton_mul_left_unit (Ψ.v_unit.map _) _
  have hDq : IsDistinguished V (((ψ.toRingHom.comp J).comp Ψ.Φ) (C₂.definingEquation p)) :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V n₂ S₂ C₂ _ τ₃ hL₃
  have hChartDistLe : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C₂ jm ((ψ.toRingHom.comp J).comp Ψ.Φ) ≤ V.v ϖ ^ (N + 1) := by
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance
    refine Finset.sup_le fun i _ => ?_
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartDistanceEstimates.untiltNorm_congr_of_span_eq hspq, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartDistanceEstimates.untiltNorm_congr_of_span_eq hspq]
    obtain ⟨hTm, hmul, -, -, -, -, -, -, -, hunit, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hDψ
    obtain ⟨W, hW⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftExists.exists_unit_map_monomial_pow_eq_teichmuller_mul V C₂ N (j''.comp Ψ.Φ) τ₂' hL₂'
    rw [RingHom.comp_apply] at hW
    have hden : untiltNorm V (ψ (J (C''.definingEquation p))) (jm (C₂.logFactor i)) =
        untiltNorm V (ψ (J (C''.definingEquation p))) (j'' (Ψ.Φ (C₂.logFactor i))) := by
      rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftAdditive.map_logFactor_eq_of_isMoveLift V C₂ N (j''.comp Ψ.Φ) jm β' hmm i, hmul]
      have hu : IsUnit (1 + (j''.comp Ψ.Φ) (∏ m, C₂.coord m ^ (N * C₂.α m)) *
          (if i ∈ C₂.xs then WittVector.teichmuller p (β' i) else 0)) := by
        rw [RingHom.comp_apply, hW, mul_assoc]
        exact Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.isUnit_one_add_teichmuller_mul V _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftExists.v_prod_pow_exponent_pow_lt_one V C₂ _ τ₂' hL₂' N hN) _
      rw [hunit _ hu, mul_one, RingHom.comp_apply]
    have hX2 : untiltNorm V (ψ (J (C''.definingEquation p))) (j'' (Ψ.Φ (∏ m, C₂.coord m ^ (N * C₂.α m)))) ≤ V.v ϖ ^ N := by
      rw [hW, hmul, hTm, hunit _ W.isUnit, mul_one, map_pow, hϖ₂]
    have h3 : ∀ l, j'' (Y i l) * j'' (Ψ.Φ (∏ m, C₂.coord m ^ (N * C₂.α m))) - j'' h'' *
        (j'' (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.normalizedLogJacobian Ψ D i l) * (j'' (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.refinementCoordFactor (C₁ := C₁) (C'' := C'') ι e l) *
          j'' (ι (∏ m, C₁.coord m ^ (N * C₁.α m))))) ∈ Ideal.span {j'' (C''.definingEquation p)} := by
      intro l
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (hY i l)
      refine Ideal.mem_span_singleton'.mpr ⟨j'' a, ?_⟩
      rw [← map_mul, ha]
      simp only [map_sub, map_mul]
      ring
    have hp := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftAdditive.untiltNorm_p_le_of_isLift V C'' _ τ'' hLψ hDψ
    rw [← hϖ] at hp
    have h4 : untiltNorm V (ψ (J (C''.definingEquation p))) (∑ l, j'' (Y i l) * WittVector.teichmuller p (β (e l)) -
        j'' h'' * WittVector.teichmuller p (β' i)) ≤ V.v ϖ := by
      refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartDistanceEstimates.untiltNorm_le_of_constantCoeff_mem_span hDψ _ ϖ ?_ hp
      have ecc : WittVector.constantCoeff (∑ l, j'' (Y i l) * WittVector.teichmuller p (β (e l)) -
          j'' h'' * WittVector.teichmuller p (β' i)) = -(WittVector.constantCoeff (j'' h'') * β' i -
            ∑ l, WittVector.constantCoeff (j'' (Y i l)) * β (e l)) := by
        simp only [map_sub, map_sum, map_mul, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartDistanceEstimates.constantCoeff_teichmuller]
        ring
      rw [ecc]
      exact (Ideal.span {ϖ}).neg_mem (hcc i)
    have hc := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartDistanceEstimates.untiltNorm_sub_add_mul_le_max hDψ (ψ (J (Ψ.Φ (C₂.coord i)))) (j'' (Ψ.Φ (C₂.coord i))) (j'' (Ψ.Φ (C₂.logFactor i)))
      (j'' (Ψ.Φ (∏ m, C₂.coord m ^ (N * C₂.α m)))) (j'' h'') (j'' (C''.definingEquation p)) (WittVector.teichmuller p (β' i))
      (fun l => j'' (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.normalizedLogJacobian Ψ D i l))
      (fun l => j'' (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.refinementCoordFactor (C₁ := C₁) (C'' := C'') ι e l) * j'' (ι (∏ m, C₁.coord m ^ (N * C₁.α m))))
      (fun l => j'' (Y i l)) (fun l => WittVector.teichmuller p (ε l))
      (fun l => WittVector.teichmuller p (β (e l))) (ballRadius V ε ^ 2) (V.v ϖ ^ (N + 1)) (V.v ϖ ^ N) (V.v ϖ)
      (hCM C₂ C'' Ψ D hD j'' τ'' J ε ψ hj'' hJ hBall hDψ i) hε h3 hH h4 hF hX2
    have hnum : untiltNorm V (ψ (J (C''.definingEquation p))) (((ψ.toRingHom.comp J).comp Ψ.Φ) (C₂.coord i) - jm (C₂.coord i)) ≤
        V.v ϖ ^ (N + 1) * untiltNorm V (ψ (J (C''.definingEquation p))) (j'' (Ψ.Φ (C₂.logFactor i))) := by
      have et : jm (C₂.coord i) = j'' (Ψ.Φ (C₂.coord i)) + j'' (Ψ.Φ (C₂.logFactor i)) *
          j'' (Ψ.Φ (∏ m, C₂.coord m ^ (N * C₂.α m))) * WittVector.teichmuller p (β' i) := hmm.2 i
      rw [et]
      refine hc.trans (mul_le_mul' (max_le ?_ (max_le (le_of_eq (pow_succ _ _).symm) le_rfl)) le_rfl)
      refine (pow_le_pow_left₀ zero_le hrad 2).trans ?_
      rw [← pow_mul]
      exact pow_le_pow_of_le_one zero_le hϖ1.le (by omega)
    rw [hden]
    rcases eq_or_ne (untiltNorm V (ψ (J (C''.definingEquation p))) (j'' (Ψ.Φ (C₂.logFactor i)))) 0 with h0 | h0
    · rw [h0, div_zero]; exact zero_le
    · rw [div_le_iff₀ (pos_iff_ne_zero.mpr h0)]
      exact hnum
  have hSCq : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C₂ jm ((ψ.toRingHom.comp J).comp Ψ.Φ) :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftAdditive.isNear_trans (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.isNear_symm (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V n₂ S₂ C₂ _ _ hL₂') hDm hSCm) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartDistanceEstimates.isNear_comp_logLift Ψ hSCψ)
  have hQq : ∀ s, j₂Q s - ((ψ.toRingHom.comp J).comp Ψ.Φ) s ∈
      Ideal.span {((ψ.toRingHom.comp J).comp Ψ.Φ) (C₂.definingEquation p)} := by
    intro s
    rw [hspq]
    have h := Ideal.add_mem _ (hsp ▸ hQ s) (hcong' (Ψ.Φ s))
    rw [show ((ψ.toRingHom.comp J).comp Ψ.Φ) s = ψ (J (Ψ.Φ s)) from rfl]
    convert h using 1
    ring
  have hdvQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C₂ jm j₂Q = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C₂ jm ((ψ.toRingHom.comp J).comp Ψ.Φ) :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.distIndependentOfLift V n₂ S₂ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap _ _) hac C₂ jm jm _ j₂Q τ₂' τ₂' τ₃ τ₂Q hLm hLm hL₃ hj₂Q (fun s => by simp) hQq
      hSCq (hChartDistLe.trans_lt hv1)
  have hSCQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C₂ jm j₂Q := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftAdditive.isNear_trans hSCq (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.isNear_symm (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V n₂ S₂ C₂ _ _ hj₂Q) hDq
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartDistanceEstimates.isNear_of_sub_mem_span fun s => by rw [← neg_sub]; exact neg_mem (hQq s)))
  have hLb' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C₂ jb' τ₂ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftAdditive.isLift_of_isMoveLift V C₂ N jP₂ jb' τ₂ β' hN hjP₂ hmb'
  have hmQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C₂ jm j₂Q ≤ V.v ϖ ^ (N + 1) := hdvQ ▸ hChartDistLe
  obtain ⟨-, hult⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.distIsSymmetricUltrametric V n₂ S₂ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap _ _) hac C₂ jm jb' j₂Q τ₂' τ₂ τ₂Q hLm hLb' hj₂Q hSC1 hSCQ
    (hdv1.trans_lt hv1) (hmQ.trans_lt hv1)
  exact ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftAdditive.isNear_trans (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.isNear_symm hDm hDb' hSC1) hSCQ, hult.trans (max_le hdv1 hmQ)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.chartMoveComparison {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (V : PerfectCompleteValuation p O) (n₁ n₂ n'' : ℕ) (S₁ : Type w₁) (S₂ : Type w₂) (S'' : Type w) [CommRing S₁] [CommRing S₂]
    [CommRing S''] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartMoveComparison V n₁ n₂ n'' S₁ S₂ S'' :=
  chartMoveComparison_of_logLiftTaylorEstimate V n₁ n₂ n'' S₁ S₂ S'' (logLiftTaylorEstimate V n₂ n'' S₂ S'')

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition
