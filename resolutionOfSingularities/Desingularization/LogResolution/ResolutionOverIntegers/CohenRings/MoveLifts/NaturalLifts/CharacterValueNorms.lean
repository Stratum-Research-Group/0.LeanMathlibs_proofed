import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.TwistedSupport
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.TorusTwistLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)

universe u

namespace TwistedMoveLift.TeichmullerTwist

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K'] {l : ℕ} (G : TorusGrading k K' l)
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {tt : Fin mt → k}

theorem v_constantCoeff_teichmullerCharacter_sub_one_lt_one (γ : Fin l → Oˣ) (hγ : ∀ i, Vp.v ((γ i : O) - 1) < 1) (u : Fin l → ℤ) :
    Vp.v (WittVector.constantCoeff ((teichmullerCharacter p γ u : WittVector p O) - 1)) < 1 := by
  have h := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.TorusCharacterTwist.character_mem_unitsSubOneValLtOne Vp
    (fun k => Units.map (WittVector.teichmuller p : O →* WittVector p O) (γ k))
    (fun k => by
      show Vp.v (WittVector.constantCoeff (WittVector.teichmuller p (γ k : O)) - 1) < 1
      rw [PowerSeriesReductionMap.constantCoeff_teichmuller]; exact hγ k) u
  rw [map_sub, map_one]
  exact h

theorem untiltFieldNorm_characterValue (hC : UntiltFieldIsValued Vp) (Q : UntiltPoint Vp k K' tt) (γ : Fin l → Oˣ) (u : Fin l → ℤ) :
    untiltFieldNorm Vp Q.ξ (characterValue (teichmullerUnits Q γ) u : UntiltField Vp Q.ξ) = 1 := by
  rw [characterValue_teichmullerUnits, (hC Q.ξ Q.dist).2.2.2.2.2.1, (hC Q.ξ Q.dist).1]
  exact (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ Q.dist).2.2.2.2.2.2.2.2.2.1 _ (teichmullerCharacter p γ u).isUnit

theorem untiltFieldNorm_characterValue_sub_one_lt_one (hC : UntiltFieldIsValued Vp) (Q : UntiltPoint Vp k K' tt) (γ : Fin l → Oˣ) (hγ : ∀ i, Vp.v ((γ i : O) - 1) < 1)
    (u : Fin l → ℤ) : untiltFieldNorm Vp Q.ξ ((characterValue (teichmullerUnits Q γ) u : UntiltField Vp Q.ξ) - 1) < 1 := by
  rw [characterValue_teichmullerUnits, ← map_one (algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ)), ← map_sub,
    ← map_one (Ideal.Quotient.mk (Ideal.span {Q.ξ})), ← map_sub, (hC Q.ξ Q.dist).2.2.2.2.2.1, (hC Q.ξ Q.dist).1]
  exact UnitBallSurjectivity.untiltNorm_lt_one_of_v_constantCoeff_lt_one (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) Q.dist _ (v_constantCoeff_teichmullerCharacter_sub_one_lt_one γ hγ u)

theorem untiltFieldNorm_one (hC : UntiltFieldIsValued Vp) {ξ : WittVector p O} (hξ : IsDistinguished Vp ξ) : untiltFieldNorm Vp ξ (1 : UntiltField Vp ξ) = 1 := by
  have h := (hC ξ hξ).2.2.2.2.2.1 1
  rw [map_one] at h
  rw [h, ← map_one (Ideal.Quotient.mk (Ideal.span {ξ})), (hC ξ hξ).1]
  exact (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hξ).2.2.2.2.2.2.2.2.2.1 _ isUnit_one

theorem untiltFieldNorm_neg (hC : UntiltFieldIsValued Vp) {ξ : WittVector p O} (hξ : IsDistinguished Vp ξ) (z : UntiltField Vp ξ) :
    untiltFieldNorm Vp ξ (-z) = untiltFieldNorm Vp ξ z := by
  have h1 : untiltFieldNorm Vp ξ (-1 : UntiltField Vp ξ) = 1 := by
    have e := (hC ξ hξ).2.2.1 (-1) (-1)
    rw [neg_one_mul, neg_neg, untiltFieldNorm_one hC hξ] at e
    have hx : ((untiltFieldNorm Vp ξ (-1 : UntiltField Vp ξ) : ℝ)) * (untiltFieldNorm Vp ξ (-1 : UntiltField Vp ξ) : ℝ) = 1 := by
      exact_mod_cast e.symm
    have h0 : (0 : ℝ) ≤ (untiltFieldNorm Vp ξ (-1 : UntiltField Vp ξ) : ℝ) := NNReal.coe_nonneg _
    have : (untiltFieldNorm Vp ξ (-1 : UntiltField Vp ξ) : ℝ) = 1 := by nlinarith
    exact_mod_cast this
  rw [neg_eq_neg_one_mul, (hC ξ hξ).2.2.1, h1, one_mul]

variable (A : Subalgebra k K') (hA : G.IsHomogeneous A) (Q : UntiltPoint Vp k K' tt) (hAQ : A ≤ Q.R) (γ : Fin l → Oˣ)
variable [IsDomain (UntiltRing Vp Q.ξ)]

theorem twistedPoint_of_mem_piece (hC : UntiltFieldIsValued Vp) (hQA : Q.R ∈ spec A) (u : Fin l → ℤ) (f : K') (hfu : f ∈ G.pc u) :
    (f ∈ (twistedPoint G A hA Q hAQ γ).R ↔ f ∈ Q.R) ∧ (twistedPoint G A hA Q hAQ γ).seminorm f = Q.seminorm f ∧
      ∀ (h : f ∈ Q.R) (h₀ : f ∈ (twistedPoint G A hA Q hAQ γ).R) (x : WittVector p O),
        (Q.η ⟨f, h⟩ = algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ) (Ideal.Quotient.mk _ x) ↔
        (twistedPoint G A hA Q hAQ γ).η ⟨f, h₀⟩ = algebraMap (UntiltRing Vp (twistedPoint G A hA Q hAQ γ).ξ)
          (UntiltField Vp (twistedPoint G A hA Q hAQ γ).ξ)
            (Ideal.Quotient.mk _ ((teichmullerCharacter p γ u : WittVector p O) * x))) := by
  have hiff : f ∈ (twistedPoint G A hA Q hAQ γ).R ↔ f ∈ Q.R :=
    ⟨mem_support_of_mem_twistedSupport G A hA Q hAQ γ hQA hfu, fun h => (mem_twistedSupport_of_mem_support G A hA Q hAQ γ hQA hfu h).1⟩
  have hrel : ∀ (h : f ∈ Q.R) (h₀ : f ∈ (twistedPoint G A hA Q hAQ γ).R),
      twistedSpecialization G A hA Q hAQ γ ⟨f, h₀⟩ = (characterValue (teichmullerUnits Q γ) u : UntiltField Vp Q.ξ) * Q.η ⟨f, h⟩ := by
    intro h h₀
    exact (mem_twistedSupport_of_mem_support G A hA Q hAQ γ hQA hfu h).2
  refine ⟨hiff, ?_, fun h h₀ x => ?_⟩
  · by_cases h : f ∈ Q.R
    · have h₀ := hiff.2 h
      unfold UntiltPoint.seminorm
      rw [dif_pos h₀, dif_pos h]
      show ((untiltFieldNorm Vp Q.ξ (twistedSpecialization G A hA Q hAQ γ ⟨f, h₀⟩) : ℝ)) = _
      rw [hrel h h₀, (hC Q.ξ Q.dist).2.2.1, untiltFieldNorm_characterValue hC Q γ u, one_mul]
    · have h₀ : f ∉ (twistedPoint G A hA Q hAQ γ).R := fun h' => h (hiff.1 h')
      unfold UntiltPoint.seminorm
      rw [dif_neg h₀, dif_neg h]
  · show _ ↔ twistedSpecialization G A hA Q hAQ γ ⟨f, h₀⟩ = algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ)
      (Ideal.Quotient.mk _ ((teichmullerCharacter p γ u : WittVector p O) * x))
    rw [hrel h h₀, map_mul, map_mul, ← characterValue_teichmullerUnits]
    exact (Units.mul_right_inj _).symm

end

end TwistedMoveLift.TeichmullerTwist

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
