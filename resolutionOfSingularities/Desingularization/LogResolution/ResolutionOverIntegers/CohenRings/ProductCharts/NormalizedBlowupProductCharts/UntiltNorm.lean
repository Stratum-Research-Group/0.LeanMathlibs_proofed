import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.ResidueMapExtension
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormLaurent
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.RegularLocalizationPolynomial
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableBlowupWindow
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.GaussNormAndLiesOver
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.PowerMatchedWindowDictionary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltFrame
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPair
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FormalEtaleLifting
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.ExcellenceHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLift
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormInf
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SupGaussDecomposition
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WindowLemmaOpenBall
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesDistinguishedLocal
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogLiftFunctoriality
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}

theorem untiltRingNorm_mk (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (x : WittVector p O) :
    untiltRingNorm V ξ (Ideal.Quotient.mk _ x) = untiltNorm V ξ x := by
  obtain ⟨-, -, -, -, -, -, hcong, -, -, -, -⟩ := ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  unfold untiltRingNorm
  apply hcong
  exact Ideal.Quotient.eq.1 (Function.surjInv_eq Ideal.Quotient.mk_surjective _)

noncomputable abbrev wittImage (Vp : PerfectCompleteValuation p O) (ξ : WittVector p O) (a : WittVector p O) : UntiltField Vp ξ :=
  algebraMap (UntiltRing Vp ξ) (UntiltField Vp ξ) (Ideal.Quotient.mk _ a)

theorem untiltFieldNorm_wittImage {ξ : WittVector p O} (hξ : IsDistinguished Vp ξ) (a : WittVector p O) :
    untiltFieldNorm Vp ξ (wittImage Vp ξ a) = untiltNorm Vp ξ a := by
  rw [(ChartDistanceProperties.untiltFieldIsValued Vp ξ hξ).2.2.2.2.2.1, untiltRingNorm_mk Vp hξ]

theorem untiltFieldNorm_mul {ξ : WittVector p O} (hξ : IsDistinguished Vp ξ) (x y : UntiltField Vp ξ) :
    untiltFieldNorm Vp ξ (x * y) = untiltFieldNorm Vp ξ x * untiltFieldNorm Vp ξ y := (ChartDistanceProperties.untiltFieldIsValued Vp ξ hξ).2.2.1 x y

theorem untiltFieldNorm_add_le_max {ξ : WittVector p O} (hξ : IsDistinguished Vp ξ) (x y : UntiltField Vp ξ) :
    untiltFieldNorm Vp ξ (x + y) ≤ max (untiltFieldNorm Vp ξ x) (untiltFieldNorm Vp ξ y) := (ChartDistanceProperties.untiltFieldIsValued Vp ξ hξ).2.2.2.1 x y

theorem untiltNorm_le_one {ξ : WittVector p O} (hξ : IsDistinguished Vp ξ) (a : WittVector p O) : untiltNorm Vp ξ a ≤ 1 :=
  (ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ).2.2.2.2.2.1 a

theorem untiltFieldNorm_wittImage_le_one {ξ : WittVector p O} (hξ : IsDistinguished Vp ξ) (a : WittVector p O) : untiltFieldNorm Vp ξ (wittImage Vp ξ a) ≤ 1 := by
  rw [untiltFieldNorm_wittImage hξ]; exact untiltNorm_le_one hξ a

theorem untiltFieldNorm_neg {ξ : WittVector p O} (hξ : IsDistinguished Vp ξ) (x : UntiltField Vp ξ) : untiltFieldNorm Vp ξ (-x) = untiltFieldNorm Vp ξ x := by
  have h1 : untiltFieldNorm Vp ξ (wittImage Vp ξ (-1)) = 1 := by
    rw [untiltFieldNorm_wittImage hξ]; exact (ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ).2.2.2.2.2.2.2.2.2.1 _ isUnit_one.neg
  have e : -x = wittImage Vp ξ (-1) * x := by
    unfold wittImage; rw [map_neg, map_one, map_neg, map_one, neg_one_mul]
  rw [e, untiltFieldNorm_mul hξ, h1, one_mul]

theorem untiltFieldNorm_sub_comm {ξ : WittVector p O} (hξ : IsDistinguished Vp ξ) (x y : UntiltField Vp ξ) :
    untiltFieldNorm Vp ξ (x - y) = untiltFieldNorm Vp ξ (y - x) := by
  rw [← neg_sub, untiltFieldNorm_neg hξ]

theorem untiltFieldNorm_sub_le_max {ξ : WittVector p O} (hξ : IsDistinguished Vp ξ) (x y w : UntiltField Vp ξ) :
    untiltFieldNorm Vp ξ (x - w) ≤ max (untiltFieldNorm Vp ξ (x - y)) (untiltFieldNorm Vp ξ (y - w)) := by
  have := untiltFieldNorm_add_le_max hξ (x - y) (y - w)
  rwa [sub_add_sub_cancel] at this

theorem untiltFieldNorm_eq_of_sub_lt {ξ : WittVector p O} (hξ : IsDistinguished Vp ξ) {x y : UntiltField Vp ξ}
    (h : untiltFieldNorm Vp ξ (x - y) < untiltFieldNorm Vp ξ y) : untiltFieldNorm Vp ξ x = untiltFieldNorm Vp ξ y := by
  have h1 : untiltFieldNorm Vp ξ x ≤ untiltFieldNorm Vp ξ y := by
    have := untiltFieldNorm_add_le_max hξ (x - y) y
    rw [sub_add_cancel] at this
    exact this.trans (max_le h.le le_rfl)
  refine le_antisymm h1 ?_
  have := untiltFieldNorm_sub_le_max hξ y x 0
  rw [sub_zero, sub_zero, untiltFieldNorm_sub_comm hξ] at this
  rcases le_max_iff.mp this with h2 | h2
  · exact absurd h2 (not_le.mpr h)
  · exact h2

theorem exists_wittImage_eq_of_untiltFieldNorm_le_one {ξ : WittVector p O} (hξ : IsDistinguished Vp ξ) {x : UntiltField Vp ξ} (h : untiltFieldNorm Vp ξ x ≤ 1) :
    ∃ a : WittVector p O, wittImage Vp ξ a = x := by
  obtain ⟨y, hy⟩ := ((ChartDistanceProperties.untiltFieldIsValued Vp ξ hξ).2.2.2.2.2.2 x).mp h
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨a, hy⟩

theorem untiltNorm_lt_one_iff {ξ : WittVector p O} (hξ : IsDistinguished Vp ξ) (a : WittVector p O) :
    untiltNorm Vp ξ a < 1 ↔ Vp.v (a.coeff 0) < 1 := by
  have h := GaussNormTeichmullerMonomials.untiltNorm_eq_one_iff (ChartDistanceProperties.untiltNormIsValuation Vp) hξ a
  constructor
  · intro h1; exact lt_of_le_of_ne (Vp.le_one _) (fun e => absurd (h.mpr e) h1.ne)
  · intro h1; exact lt_of_le_of_ne (untiltNorm_le_one hξ a) (fun e => absurd (h.mp e) h1.ne)

theorem untiltNorm_lt_one_iff_untiltNorm_lt_one {ξ₁ ξ₂ : WittVector p O} (h₁ : IsDistinguished Vp ξ₁) (h₂ : IsDistinguished Vp ξ₂) (a : WittVector p O) :
    untiltNorm Vp ξ₁ a < 1 ↔ untiltNorm Vp ξ₂ a < 1 := by
  rw [untiltNorm_lt_one_iff h₁, untiltNorm_lt_one_iff h₂]

theorem v_coeff_zero_lt_one {ξ : WittVector p O} (hξ : IsDistinguished Vp ξ) : Vp.v (ξ.coeff 0) < 1 := by
  obtain ⟨a, w, ha, -, rfl⟩ := hξ
  have e : (WittVector.teichmuller p a + (p : WittVector p O) * w).coeff 0 = a := by
    rw [← WittVector.constantCoeff_apply, map_add, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, add_zero,
      WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
  rw [e]; exact ha

theorem untiltNorm_distinguished_lt_one {ξ₁ ξ₂ : WittVector p O} (h₁ : IsDistinguished Vp ξ₁) (h₂ : IsDistinguished Vp ξ₂) : untiltNorm Vp ξ₂ ξ₁ < 1 :=
  (untiltNorm_lt_one_iff h₂ ξ₁).mpr (v_coeff_zero_lt_one h₁)

theorem untiltNorm_sub_lt_one_of_wittImage_eq {ξ₁ ξ₂ : WittVector p O} (h₁ : IsDistinguished Vp ξ₁) (h₂ : IsDistinguished Vp ξ₂) {a b : WittVector p O}
    (h : wittImage Vp ξ₁ a = wittImage Vp ξ₁ b) : untiltNorm Vp ξ₂ (a - b) < 1 := by
  have h' := IsFractionRing.injective (UntiltRing Vp ξ₁) (UntiltField Vp ξ₁) h
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq.mp h')
  rw [← ht, (ChartDistanceProperties.untiltNormIsValuation Vp ξ₂ h₂).2.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (untiltNorm_le_one h₂ t)) (untiltNorm_distinguished_lt_one h₁ h₂)

theorem wittImage_sub {ξ : WittVector p O} (a b : WittVector p O) : wittImage Vp ξ a - wittImage Vp ξ b = wittImage Vp ξ (a - b) := by
  unfold wittImage; rw [map_sub, map_sub]

theorem wittImage_mul {ξ : WittVector p O} (a b : WittVector p O) : wittImage Vp ξ a * wittImage Vp ξ b = wittImage Vp ξ (a * b) := by
  unfold wittImage; rw [map_mul, map_mul]

theorem wittImage_add {ξ : WittVector p O} (a b : WittVector p O) : wittImage Vp ξ a + wittImage Vp ξ b = wittImage Vp ξ (a + b) := by
  unfold wittImage; rw [map_add, map_add]

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift
