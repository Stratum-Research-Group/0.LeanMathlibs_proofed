import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.UntiltCenterPredicates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.SeminormPointCenters
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.CentersOfRestrictions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.UnitTwist
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.LocalSubalgebras
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators


namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas


universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace CenterOfUnitBall
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization (unitBall seminorm_mul seminorm_one seminorm_add_le_max seminorm_zero seminorm_nonneg isUnitIn_support_of_seminorm_ne_zero seminorm_inv_mul_self isUnitIn_mul)

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {nt : ℕ} {t : Fin nt → k}
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.CenterOfUnitBall.seminorm_inv_eq_one (Q : UntiltPoint Vp k K t) {x : K} (hx : IsUnitIn Q.R x) (h : Q.seminorm x = 1) : Q.seminorm x⁻¹ = 1 := by
  have e := seminorm_inv_mul_self (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp) Q hx
  rwa [h, mul_one] at e

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.CenterOfUnitBall.valueLtOneIdeal (Q : UntiltPoint Vp k K t) (A : Subalgebra k K) (hA : A ≤ unitBall (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp) Q) : Ideal A where
  carrier := {x | Q.seminorm (x : K) < 1}
  zero_mem' := by
    show Q.seminorm ((0 : A) : K) < 1
    rw [ZeroMemClass.coe_zero, seminorm_zero (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp) Q]; norm_num
  add_mem' := by
    intro a b ha hb
    have ha' : Q.seminorm (a : K) < 1 := ha
    have hb' : Q.seminorm (b : K) < 1 := hb
    show Q.seminorm ((a + b : A) : K) < 1
    rw [AddMemClass.coe_add]
    exact lt_of_le_of_lt (seminorm_add_le_max (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp) Q (hA a.2).1 (hA b.2).1) (max_lt ha' hb')
  smul_mem' := by
    intro a b hb
    have hb' : Q.seminorm (b : K) < 1 := hb
    show Q.seminorm ((a * b : A) : K) < 1
    rw [MulMemClass.coe_mul, seminorm_mul (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp) Q (hA a.2).1 (hA b.2).1]
    have h1 := (hA a.2).2
    nlinarith [seminorm_nonneg (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp) Q (a : K), seminorm_nonneg (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp) Q (b : K)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.CenterOfUnitBall.exists_mem_spec_isCenter_of_le_unitBall (Q : UntiltPoint Vp k K t) (A : Subalgebra k K) (hA : A ≤ unitBall (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp) Q) :
    ∃ R' ∈ spec A, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R' := by
  have hC := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp
  have hp : (valueLtOneIdeal Q A hA).IsPrime := by
    refine ⟨(Ideal.ne_top_iff_one _).2 ?_, ?_⟩
    · show ¬ Q.seminorm ((1 : A) : K) < 1
      rw [OneMemClass.coe_one, seminorm_one hC Q]; exact lt_irrefl 1
    · intro a b hab
      have hab' : Q.seminorm ((a * b : A) : K) < 1 := hab
      rw [MulMemClass.coe_mul, seminorm_mul hC Q (hA a.2).1 (hA b.2).1] at hab'
      by_contra hn
      rw [not_or] at hn
      have ha : ¬ Q.seminorm (a : K) < 1 := hn.1
      have hb : ¬ Q.seminorm (b : K) < 1 := hn.2
      rw [not_lt] at ha hb
      nlinarith
  have hv1 : ∀ b : A, b ∉ valueLtOneIdeal Q A hA → Q.seminorm (b : K) = 1 := fun b hb =>
    le_antisymm (hA b.2).2 (not_lt.1 hb)
  have hball : localizationAt A (valueLtOneIdeal Q A hA) ≤ unitBall hC Q := by
    unfold localizationAt
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact hA hx
    · have hu := isUnitIn_support_of_seminorm_ne_zero hC Q (hA b.2).1 (by rw [hv1 b hb]; exact one_ne_zero)
      exact ⟨hu.2.2, (seminorm_inv_eq_one Q hu (hv1 b hb)).le⟩
  refine ⟨_, ⟨_, hp, rfl⟩, fun f hf => (hball hf).1, fun f hf => ⟨(hball hf).2, ?_⟩⟩
  constructor
  · intro hlt hu
    have hu' : IsUnitIn Q.R f := ⟨(hball hu.1).1, hu.2.1, (hball hu.2.2).1⟩
    have e := seminorm_inv_mul_self hC Q hu'
    have h1 := (hball hu.2.2).2
    nlinarith [seminorm_nonneg hC Q f, seminorm_nonneg hC Q f⁻¹]
  · intro hnu
    by_contra hge
    apply hnu
    obtain ⟨a, b, hb, rfl⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.mem_localizationAt_iff hp).1 hf
    have hb1 := hv1 b hb
    have hbu := isUnitIn_support_of_seminorm_ne_zero hC Q (hA b.2).1 (by rw [hb1]; exact one_ne_zero)
    have hbi := seminorm_inv_eq_one Q hbu hb1
    have hva : Q.seminorm ((a : K) / b) = Q.seminorm a := by
      rw [div_eq_mul_inv, seminorm_mul hC Q (hA a.2).1 hbu.2.2, hbi, mul_one]
    have ha : a ∉ valueLtOneIdeal Q A hA := by
      show ¬ Q.seminorm (a : K) < 1
      rwa [← hva]
    have hU : ∀ {c : A}, c ∉ valueLtOneIdeal Q A hA → IsUnitIn (localizationAt A (valueLtOneIdeal Q A hA)) (c : K) := fun {c} hc =>
      ⟨Algebra.subset_adjoin (Or.inl c.2), fun h => hc (by rw [show c = 0 from Subtype.ext h]; exact zero_mem _),
        Algebra.subset_adjoin (Or.inr ⟨c, hc, rfl⟩)⟩
    have hua := hU ha
    have hub := hU hb
    rw [div_eq_mul_inv]
    exact isUnitIn_mul hua ⟨hub.2.2, inv_ne_zero hub.2.1, by rw [inv_inv]; exact hub.1⟩
end
end CenterOfUnitBall

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization (unitBall isUnitIn_support_of_seminorm_ne_zero)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.extensionIsCentredInChart {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p] :
    ExtensionIsCentredInChart Vp Λ kb := by
  intro red nt t KV _ _ _ j F FV V TD ek CD _ P z hz hcz c hc Q' hres htilt hQ hh
  have hC := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp
  refine CenterOfUnitBall.exists_mem_spec_isCenter_of_le_unitBall Q' _ ?_
  have hty : ∀ s, freeFiberCoordValue CD s ∈ Q'.R ∧ Q'.seminorm (freeFiberCoordValue CD s) ≤ 1 := fun s =>
    ⟨(htilt s).1, by rw [PolydiscEvaluation.UnitTwist.seminorm_eq_of_isTiltAt Q' (htilt s)]; exact_mod_cast Vp.le_one _⟩
  have hty1 : ∀ s ∈ unitCoords CD, IsUnitIn Q'.R (freeFiberCoordValue CD s) ∧ Q'.seminorm (freeFiberCoordValue CD s)⁻¹ ≤ 1 := by
    intro s hs
    have e : Q'.seminorm (freeFiberCoordValue CD s) = 1 := by rw [PolydiscEvaluation.UnitTwist.seminorm_eq_of_isTiltAt Q' (htilt s), hc s hs, NNReal.coe_one]
    have hu := isUnitIn_support_of_seminorm_ne_zero hC Q' (htilt s).1 (by rw [e]; exact one_ne_zero)
    exact ⟨hu, (CenterOfUnitBall.seminorm_inv_eq_one Q' hu e).le⟩
  have hB : CD.P.B₀ ≤ unitBall hC Q' := by
    rw [CD.P.hB₀, Algebra.adjoin_le_iff]
    rintro x (((⟨a, -, rfl⟩ | ⟨i, hi, rfl | rfl⟩) | ⟨i, hi, rfl | rfl⟩) | ⟨k, rfl⟩)
    · have ha : (a : KV) ∈ z := GradedChartHypotheses.LiftSpecialization.le_of_mem_spec hz a.2
      have hmem : TD.ι (a : KV) ∈ Q'.R := by
        have h := hcz.1 ha
        rw [hres.2.1] at h
        exact h
      refine ⟨hmem, ?_⟩
      rw [← TiltIdealTransfer.TiltSeminormPointsCoverOfMoveRefinement.seminorm_eq_of_isRestriction hres]
      exact (hcz.2 _ ha).1
    · exact hty (Sum.inl ⟨i, hi⟩)
    · have h := hty1 (Sum.inl ⟨i, hi⟩) (fun k h => by cases h)
      exact ⟨h.1.2.2, h.2⟩
    · exact hty (Sum.inr (Sum.inl ⟨i, hi⟩))
    · have h := hty1 (Sum.inr (Sum.inl ⟨i, hi⟩)) (fun k h => by cases h)
      exact ⟨h.1.2.2, h.2⟩
    · exact hty (Sum.inr (Sum.inr k))
  rw [CD.P.hR, Algebra.adjoin_le_iff]
  rintro x (hx | hx)
  · exact hB hx
  · rw [Set.mem_singleton_iff] at hx
    subst hx
    have h0 : CD.P.h₀ ∈ Q'.R := (hB CD.P.h₀B).1
    have hu := isUnitIn_support_of_seminorm_ne_zero hC Q' h0 (by rw [hh]; exact one_ne_zero)
    exact ⟨hu.2.2, (CenterOfUnitBall.seminorm_inv_eq_one Q' hu hh).le⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter
