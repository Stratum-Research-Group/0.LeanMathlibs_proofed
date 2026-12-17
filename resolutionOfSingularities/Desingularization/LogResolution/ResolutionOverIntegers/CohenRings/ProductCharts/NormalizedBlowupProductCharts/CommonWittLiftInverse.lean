import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.CommonWittLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupLocal end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupLocal

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
variable {Λ K' : Type u} [CommRing Λ] [Field K'] [Algebra Λ K'] {mm : ℕ} {t : Fin mm → Λ} {P' Q' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ K' t}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift.untiltNorm_eq_one_of_isDistinguished {ξ₁ ξ₂ : WittVector p O} (h₁ : IsDistinguished Vp ξ₁) (h₂ : IsDistinguished Vp ξ₂) {a : WittVector p O}
    (h : untiltNorm Vp ξ₁ a = 1) : untiltNorm Vp ξ₂ a = 1 := by
  refine le_antisymm (untiltNorm_le_one h₂ a) (not_lt.mp fun hc => ?_)
  rw [← untiltNorm_lt_one_iff_untiltNorm_lt_one h₁ h₂, h] at hc
  exact lt_irrefl _ hc

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift.untiltFieldNorm_eval_eq_one_of_hasCommonWittLift {f : K'} (hf : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift.HasCommonWittLift P' Q' f) (h1 : f ∈ P'.R) (h2 : f ∈ Q'.R)
    (hn : untiltFieldNorm Vp P'.ξ (P'.η ⟨f, h1⟩) = 1) : untiltFieldNorm Vp Q'.ξ (Q'.η ⟨f, h2⟩) = 1 := by
  obtain ⟨_, _, a, ha, hlt⟩ := hf
  rw [← ha, untiltFieldNorm_wittImage P'.dist] at hn
  have hq : untiltFieldNorm Vp Q'.ξ (wittImage Vp Q'.ξ a) = 1 := by
    rw [untiltFieldNorm_wittImage Q'.dist]
    exact untiltNorm_eq_one_of_isDistinguished P'.dist Q'.dist hn
  rw [untiltFieldNorm_eq_of_sub_lt Q'.dist (hlt.trans_eq hq.symm), hq]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift.isUnitIn_support_of_untiltFieldNorm_eq_one {P : UntiltPoint Vp Λ K' t} {f : K'} (h : f ∈ P.R) (hn : untiltFieldNorm Vp P.ξ (P.η ⟨f, h⟩) = 1) : IsUnitIn P.R f := by
  by_contra hc
  have h0 := (P.ker ⟨f, h⟩).mpr hc
  rw [h0, ((ChartDistanceProperties.untiltFieldIsValued Vp P.ξ P.dist).2.2.2.2.1 0).mpr rfl] at hn
  exact zero_ne_one hn

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift.eval_inv_mul_eval {P : UntiltPoint Vp Λ K' t} {f : K'} (h : f ∈ P.R) (hi : f⁻¹ ∈ P.R) (hf0 : f ≠ 0) :
    P.η ⟨f⁻¹, hi⟩ * P.η ⟨f, h⟩ = 1 := by
  rw [← map_mul, ← map_one P.η]
  congr 1
  exact Subtype.ext (inv_mul_cancel₀ hf0)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift.hasCommonWittLift_inv {f : K'} (hf : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift.HasCommonWittLift P' Q' f) (h1 : f ∈ P'.R) (hi : f⁻¹ ∈ P'.R)
    (hn : untiltFieldNorm Vp P'.ξ (P'.η ⟨f, h1⟩) = 1) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift.HasCommonWittLift P' Q' f⁻¹ := by
  have hf' := hf
  obtain ⟨_, h2, a, ha, hlt⟩ := hf
  have hq1 := untiltFieldNorm_eval_eq_one_of_hasCommonWittLift hf' h1 h2 hn
  have hU := isUnitIn_support_of_untiltFieldNorm_eq_one h2 hq1
  have hf0 : f ≠ 0 := hU.2.1
  have e2 := eval_inv_mul_eval h2 hU.2.2 hf0
  have e1 := eval_inv_mul_eval h1 hi hf0
  have hpi : untiltFieldNorm Vp P'.ξ (P'.η ⟨f⁻¹, hi⟩) = 1 := by
    have := congrArg (untiltFieldNorm Vp P'.ξ) e1
    rwa [untiltFieldNorm_mul P'.dist, hn, mul_one, untiltFieldNorm_one P'.dist] at this
  have hqi : untiltFieldNorm Vp Q'.ξ (Q'.η ⟨f⁻¹, hU.2.2⟩) = 1 := by
    have := congrArg (untiltFieldNorm Vp Q'.ξ) e2
    rwa [untiltFieldNorm_mul Q'.dist, hq1, mul_one, untiltFieldNorm_one Q'.dist] at this
  obtain ⟨β, hβ⟩ := exists_wittImage_eq_of_untiltFieldNorm_le_one P'.dist (x := P'.η ⟨f⁻¹, hi⟩) hpi.le
  refine ⟨hi, hU.2.2, β, hβ, ?_⟩
  have hβa : untiltNorm Vp Q'.ξ (β * a - 1) < 1 := by
    apply untiltNorm_sub_lt_one_of_wittImage_eq P'.dist Q'.dist
    rw [← wittImage_mul, hβ, ha, e1]
    unfold wittImage; rw [map_one, map_one]
  have e : Q'.η ⟨f⁻¹, hU.2.2⟩ - wittImage Vp Q'.ξ β = Q'.η ⟨f⁻¹, hU.2.2⟩ *
      (-(wittImage Vp Q'.ξ β * wittImage Vp Q'.ξ a - 1) + wittImage Vp Q'.ξ β * (wittImage Vp Q'.ξ a - Q'.η ⟨f, h2⟩)) := by
    linear_combination (wittImage Vp Q'.ξ β) * e2
  rw [e, untiltFieldNorm_mul Q'.dist, hqi, one_mul]
  refine lt_of_le_of_lt (untiltFieldNorm_add_le_max Q'.dist _ _) (max_lt ?_ ?_)
  · rw [untiltFieldNorm_neg Q'.dist, wittImage_mul, show (1 : UntiltField Vp Q'.ξ) = wittImage Vp Q'.ξ 1 by unfold wittImage; rw [map_one, map_one],
      wittImage_sub, untiltFieldNorm_wittImage Q'.dist]
    exact hβa
  · rw [untiltFieldNorm_mul Q'.dist, untiltFieldNorm_sub_comm Q'.dist]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (untiltFieldNorm_wittImage_le_one Q'.dist β)) hlt

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift.isCloseToTeichmuller_mul_of_hasCommonWittLift {u m : K'} (hu : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift.HasCommonWittLift P' Q' u) (hu1 : ∀ h, untiltFieldNorm Vp P'.ξ (P'.η ⟨u, h⟩) = 1) {b : O} (hb : b ≠ 0)
    (hP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsCloseToTeichmuller P' m b) (hQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsCloseToTeichmuller Q' m b) : ∃ b' : O, b' ≠ 0 ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsCloseToTeichmuller P' (u * m) b' ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsCloseToTeichmuller Q' (u * m) b' := by
  have hle := untiltFieldNorm_eval_le_one_of_hasCommonWittLift hu
  obtain ⟨h1, h2, a, ha, hlt⟩ := hu
  obtain ⟨hmP, hltP⟩ := hP
  obtain ⟨hmQ, hltQ⟩ := hQ
  have hua : untiltNorm Vp P'.ξ a = 1 := by rw [← untiltFieldNorm_wittImage P'.dist, ha]; exact hu1 h1
  have ha0 : Vp.v (a.coeff 0) = 1 := (GaussNormTeichmullerMonomials.untiltNorm_eq_one_iff (ChartDistanceProperties.untiltNormIsValuation Vp) P'.dist a).mp hua
  have hvb : Vp.v (a.coeff 0 * b) = Vp.v b := by rw [map_mul, ha0, one_mul]
  have hb' : a.coeff 0 * b ≠ 0 := by
    intro h0; rw [h0, map_zero] at hvb; exact hb (Vp.eq_zero b hvb.symm)
  have hsub : ∀ {ξ : WittVector p O}, IsDistinguished Vp ξ →
      untiltFieldNorm Vp ξ (wittImage Vp ξ a - wittImage Vp ξ (WittVector.teichmuller p (a.coeff 0))) < 1 := fun hξ => by
    rw [wittImage_sub, untiltFieldNorm_wittImage hξ]; exact GaussNormTeichmullerMonomials.untiltNorm_sub_teichmuller_coeff_zero_lt_one (ChartDistanceProperties.untiltNormIsValuation Vp) hξ a
  refine ⟨a.coeff 0 * b, hb', ⟨P'.R.mul_mem h1 hmP, ?_⟩, ⟨Q'.R.mul_mem h2 hmQ, ?_⟩⟩
  · rw [hvb, show P'.η ⟨u * m, P'.R.mul_mem h1 hmP⟩ = P'.η ⟨u, h1⟩ * P'.η ⟨m, hmP⟩ from
      map_mul P'.η ⟨u, h1⟩ ⟨m, hmP⟩]
    have := untiltFieldNorm_mul_sub_wittImage_teichmuller_lt P'.dist (y := P'.η ⟨u, h1⟩) (X := P'.η ⟨m, hmP⟩) (u₀ := a.coeff 0) hb hltP
      (by rw [← ha]; exact untiltFieldNorm_wittImage_le_one P'.dist a) (by rw [← ha]; exact hsub P'.dist)
    exact_mod_cast this
  · rw [hvb, show Q'.η ⟨u * m, Q'.R.mul_mem h2 hmQ⟩ = Q'.η ⟨u, h2⟩ * Q'.η ⟨m, hmQ⟩ from
      map_mul Q'.η ⟨u, h2⟩ ⟨m, hmQ⟩]
    have := untiltFieldNorm_mul_sub_wittImage_teichmuller_lt Q'.dist (y := Q'.η ⟨u, h2⟩) (X := Q'.η ⟨m, hmQ⟩) (u₀ := a.coeff 0) hb hltQ (hle h2)
      (lt_of_le_of_lt (untiltFieldNorm_sub_le_max Q'.dist _ (wittImage Vp Q'.ξ a) _) (max_lt hlt (hsub Q'.dist)))
    exact_mod_cast this

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift
