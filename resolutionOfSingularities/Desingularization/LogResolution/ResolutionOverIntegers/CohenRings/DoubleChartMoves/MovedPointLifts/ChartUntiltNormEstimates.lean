import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.ChartRefinement
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MoveLiftIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MoveLiftAdditivity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorusTwistInvariance
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates

namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartDistanceEstimates

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal

universe u w w₁ w₂

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartDistanceEstimates.untiltNorm_congr_of_span_eq {V : PerfectCompleteValuation p O} {ξ ξ' : WittVector p O} (h : Ideal.span {ξ} = Ideal.span {ξ'})
    (x : WittVector p O) :
    untiltNorm V ξ x = untiltNorm V ξ' x := by
  have hS : {c : O | x ∈ Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O))} =
      {c : O | x ∈ Ideal.span ({WittVector.teichmuller p c, ξ'} : Set (WittVector p O))} := by
    ext c
    simp only [Set.mem_ofPred_eq]
    rw [Set.insert_eq, Set.insert_eq, Ideal.span_union, Ideal.span_union, h]
  unfold untiltNorm
  rw [hS]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartDistanceEstimates.untiltNorm_neg {V : PerfectCompleteValuation p O} {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (x : WittVector p O) :
    untiltNorm V ξ (-x) = untiltNorm V ξ x := by
  obtain ⟨-, hmul, -, -, -, -, -, -, -, hunit, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ
  rw [neg_eq_neg_one_mul, hmul, hunit _ (isUnit_one.neg), one_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartDistanceEstimates.untiltNorm_sub_le {V : PerfectCompleteValuation p O} {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (x y : WittVector p O) :
    untiltNorm V ξ (x - y) ≤ max (untiltNorm V ξ x) (untiltNorm V ξ y) := by
  obtain ⟨-, -, hadd, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ
  rw [sub_eq_add_neg, ← untiltNorm_neg hξ y]
  exact hadd _ _

section
variable {S : Type w} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartDistanceEstimates.isNear_of_sub_mem_span {n : ℕ} {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {V : PerfectCompleteValuation p O} {j j' : S →+* WittVector p O}
    (h : ∀ s, j' s - j s ∈ Ideal.span {j' (C.definingEquation p)}) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j j' :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.isNear_of_sub_mem_span 0 (by rw [map_zero]; exact zero_lt_one) fun s => Ideal.span_mono (by simp) (h s)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartDistanceEstimates.isNear_comp_logLift {n n' : ℕ} {S' : Type w₁} [CommRing S'] {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S}
    {C' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n' S'}
    {V : PerfectCompleteValuation p O} {j j' : S →+* WittVector p O} (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p C' C)
    (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j j') :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C' (j.comp L.Φ) (j'.comp L.Φ) := by
  obtain ⟨ϖ, hϖ, hs⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.exists_sub_mem_span_of_isNear h
  refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.isNear_of_sub_mem_span ϖ hϖ fun s => ?_
  rw [RingHom.comp_apply j' L.Φ (C'.definingEquation p), L.map_equation_eq_unit_mul, map_mul, Ideal.span_insert,
    Ideal.span_singleton_mul_left_unit (L.v_unit.map j'), ← Ideal.span_insert]
  exact hs _

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartDistanceEstimates.untiltNorm_le_of_constantCoeff_mem_span {V : PerfectCompleteValuation p O} {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (z : WittVector p O) (ϖ : O)
    (hz : WittVector.constantCoeff z ∈ Ideal.span {ϖ}) (hp : untiltNorm V ξ (p : WittVector p O) ≤ V.v ϖ) :
    untiltNorm V ξ z ≤ V.v ϖ := by
  obtain ⟨hTm, hmul, hadd, -, -, hle1, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ
  obtain ⟨w, hw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftAdditive.exists_eq_teichmuller_coeff_zero_add_p_mul (p := p) z
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hz
  rw [WittVector.constantCoeff_apply] at hr
  rw [hw, ← hr]
  refine (hadd _ _).trans (max_le ?_ ?_)
  · rw [hTm, map_mul]; exact mul_le_of_le_one_left zero_le (V.le_one _)
  · rw [hmul]; exact (mul_le_of_le_one_right zero_le (hle1 _)).trans hp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartDistanceEstimates.untiltNorm_sub_add_mul_le_max {V : PerfectCompleteValuation p O} {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {m : ℕ}
    (q a b X2 H F B' : WittVector p O) (L R Yl E Bt : Fin m → WittVector p O) (r2 c d w : ℝ≥0)
    (h1 : untiltNorm V ξ (q - a - b * ∑ l, L l * E l) ≤ r2 * untiltNorm V ξ b)
    (h2 : ∀ l, E l - R l * Bt l ∈ Ideal.span {ξ})
    (h3 : ∀ l, Yl l * X2 - H * (L l * R l) ∈ Ideal.span {F})
    (hH : IsUnit H)
    (h4 : untiltNorm V ξ (∑ l, Yl l * Bt l - H * B') ≤ w)
    (hF : untiltNorm V ξ F ≤ c) (hX2 : untiltNorm V ξ X2 ≤ d) :
    untiltNorm V ξ (q - (a + b * X2 * B')) ≤ max r2 (max (d * w) c) * untiltNorm V ξ b := by
  obtain ⟨-, hmul, hadd, -, -, hle1, hcongr, -, -, hunit, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ
  choose f hf using fun l => Ideal.mem_span_singleton'.mp (h3 l)
  have hl : ∀ l, H * (L l * R l * Bt l) = X2 * (Yl l * Bt l) - F * (f l * Bt l) := by
    intro l; linear_combination (Bt l) * hf l
  have key : H * (∑ l, L l * R l * Bt l - X2 * B') =
      X2 * (∑ l, Yl l * Bt l - H * B') - F * ∑ l, f l * Bt l := by
    calc H * (∑ l, L l * R l * Bt l - X2 * B') = ∑ l, H * (L l * R l * Bt l) - H * X2 * B' := by
          rw [mul_sub, Finset.mul_sum]; ring
      _ = ∑ l, (X2 * (Yl l * Bt l) - F * (f l * Bt l)) - H * X2 * B' := by
          rw [Finset.sum_congr rfl fun l _ => hl l]
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  have hT : untiltNorm V ξ (∑ l, L l * R l * Bt l - X2 * B') ≤ max (d * w) c := by
    have e1 := hmul H (∑ l, L l * R l * Bt l - X2 * B')
    rw [hunit H hH, one_mul] at e1
    rw [← e1, key]
    refine (untiltNorm_sub_le hξ _ _).trans (max_le_max ?_ ?_)
    · rw [hmul]; exact mul_le_mul' hX2 h4
    · rw [hmul]; exact (mul_le_mul' hF (hle1 _)).trans (le_of_eq (mul_one c))
  have hE : untiltNorm V ξ (∑ l, L l * E l - X2 * B') = untiltNorm V ξ (∑ l, L l * R l * Bt l - X2 * B') := by
    refine hcongr _ _ ?_
    have e2 : (∑ l, L l * E l - X2 * B') - (∑ l, L l * R l * Bt l - X2 * B') =
        ∑ l, L l * (E l - R l * Bt l) := by
      rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e2]
    exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (h2 l)
  have e3 : q - (a + b * X2 * B') = (q - a - b * ∑ l, L l * E l) + b * (∑ l, L l * E l - X2 * B') := by
    ring
  rw [e3]
  refine (hadd _ _).trans (max_le ?_ ?_)
  · exact h1.trans (mul_le_mul' (le_max_left _ _) le_rfl)
  · rw [hmul, hE, mul_comm]
    exact mul_le_mul' (hT.trans (le_max_right _ _)) le_rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartDistanceEstimates.constantCoeff_teichmuller (b : O) : WittVector.constantCoeff (WittVector.teichmuller p b) = b := by
  rw [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]

section
variable {n n₁ n'' : ℕ} {S : Type w} {S₁ : Type w₁} {S'' : Type w₂} [CommRing S] [CommRing S₁] [CommRing S'']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartDistanceEstimates.untiltNorm_logFactor_ne_zero (V : PerfectCompleteValuation p O) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j : S →+* WittVector p O) (τ : Fin n → O)
    (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ)
    {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (l : Fin n) : untiltNorm V ξ (j (C.logFactor l)) ≠ 0 := by
  obtain ⟨hTm, hmul, -, -, -, -, -, -, -, hunit, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ
  by_cases hl : l ∈ C.xs
  · obtain ⟨w, hw, he⟩ := hj.1 l hl
    simp only [StrictLogChart.logFactor, if_pos hl]
    rw [he, hmul, hTm, hunit _ hw, mul_one]
    intro h0
    apply hj.2.1
    refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
    rw [V.eq_zero _ h0]
    exact zero_pow (by have := C.α_pos l hl; omega)
  · simp only [StrictLogChart.logFactor, if_neg hl, map_one]
    rw [hunit _ isUnit_one]
    exact one_ne_zero

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartDistanceEstimates.coord_eq_add_logFactor_mul_of_isMoveLift {C₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n₁ S₁} {C'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n'' S''} {ι : S₁ →+* S''}
    {e : Fin n'' ≃ Fin n₁}
    (hR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.IsRefinement C₁ C'' ι e) (V : PerfectCompleteValuation p O) (N : ℕ) (j'' jbb : S'' →+* WittVector p O)
    (jb : S₁ →+* WittVector p O)
    (β : Fin n₁ → O) (hm : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsMoveLift V C₁ N (j''.comp ι) β jb) (hbb : jbb.comp ι = jb)
    (l : Fin n'') :
    jbb (C''.coord l) = j'' (C''.coord l) + j'' (C''.logFactor l) *
      (j'' (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.refinementCoordFactor (C₁ := C₁) (C'' := C'') ι e l) *
        j'' (ι (∏ m, C₁.coord m ^ (N * C₁.α m))) * WittVector.teichmuller p (β (e l))) := by
  have h1 : jbb (C''.coord l) = jb (C₁.coord (e l)) := by rw [hR.1 l, ← hbb]; rfl
  rw [h1, hm.2 (e l)]
  simp only [RingHom.comp_apply]
  rw [← hR.1 l]
  have hν : j'' (ι (C₁.logFactor (e l))) =
      j'' (C''.logFactor l) * j'' (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.refinementCoordFactor (C₁ := C₁) (C'' := C'') ι e l) := by
    by_cases hl : l ∈ C''.xs
    · have h2 : e l ∈ C₁.xs := hR.2 l hl
      simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.refinementCoordFactor, if_pos hl, StrictLogChart.logFactor, if_pos h2, map_one, mul_one]
      rw [hR.1 l]
    · simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.refinementCoordFactor, if_neg hl, StrictLogChart.logFactor, map_one, one_mul]
  rw [hν]; ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartDistanceEstimates.teichmuller_sub_mem_span_of_isOpenUnitBallPoint (V : PerfectCompleteValuation p O) (C'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n'' S'') (j'' jbb : S'' →+* WittVector p O)
    (τ'' : Fin n'' → O)
    (hj'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C'' j'' τ'') (R : Fin n'' → WittVector p O)
    (hRel : ∀ l, jbb (C''.coord l) = j'' (C''.coord l) + j'' (C''.logFactor l) * R l)
    (J : S'' →+* MvPowerSeries (Fin n'') (WittVector p O)) (hJ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap C'' j'' J)
    (ε : Fin n'' → O)
    (ψ : MvPowerSeries (Fin n'') (WittVector p O) →ₐ[WittVector p O] WittVector p O) (hB : IsOpenUnitBallPoint V ε ψ)
    {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    (hc : ∀ s, jbb s - ψ (J s) ∈ Ideal.span {ξ}) (l : Fin n'') :
    WittVector.teichmuller p (ε l) - R l ∈ Ideal.span {ξ} := by
  obtain ⟨-, hmul, -, -, hzero, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ
  have hψ : ψ (J (C''.coord l)) = j'' (C''.coord l) + j'' (C''.logFactor l) * WittVector.teichmuller p (ε l) := by
    rw [hJ.2 l, map_add, map_mul, AlgHom.commutes, AlgHom.commutes, hB.2 l]
    rfl
  have hmem : j'' (C''.logFactor l) * (R l - WittVector.teichmuller p (ε l)) ∈ Ideal.span {ξ} := by
    have := hc (C''.coord l)
    rw [hRel l, hψ] at this
    convert this using 1; ring
  have h0 := (hzero _).mpr hmem
  rw [hmul] at h0
  have h1 : untiltNorm V ξ (R l - WittVector.teichmuller p (ε l)) = 0 :=
    (mul_eq_zero.mp h0).resolve_left (untiltNorm_logFactor_ne_zero V C'' j'' τ'' hj'' hξ l)
  rw [← neg_sub]
  exact (Ideal.span {ξ}).neg_mem ((hzero _).mp h1)
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartDistanceEstimates
