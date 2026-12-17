import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.CenteredPoints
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
variable (A : Subalgebra k K') (hA : G.IsHomogeneous A) (Q : UntiltPoint Vp k K' tt) (hAQ : A ≤ Q.R) (γ : Fin l → Oˣ)
variable [IsDomain (UntiltRing Vp Q.ξ)]

theorem isCenter_twistedPoint (hC : UntiltFieldIsValued Vp) (hQA : Q.R ∈ spec A) (hγ : ∀ i, Vp.v ((γ i : O) - 1) < 1)
    {Asp : PointSpace k K'} (hInv : G.IsCoveredByHomogeneousCharts Asp) {R : Subalgebra k K'} (hR : R ∈ Asp) (hc : IsCenter Q R) :
    IsCenter (twistedPoint G A hA Q hAQ γ) R := by
  obtain ⟨A', -, hA'i, hRA', -⟩ := hInv R hR
  obtain ⟨q', hq', rfl⟩ := hRA'
  rw [isCenter_iff_isCenteredAt] at hc ⊢
  show IsCentredAt (twistedSupport G A hA Q hAQ γ) (twistedSpecialization G A hA Q hAQ γ) _
  refine isCentredAt_of_norm_sub_lt_one hC Q.dist (Q.η : Q.R →+* UntiltField Vp Q.ξ) (twistedSpecialization G A hA Q hAQ γ) (twistedSpecialization_eq_zero_iff G A hA Q hAQ γ) hq'
    (norm_sub_lt_one_of_forall_piece G hC Q.dist hA'i _ _ fun v x hxA hxv => ?_) hc
  have h₁ : x ∈ Q.R := hc.1 (AdjoinInverseChart.le_localizationAt A' q' hxA)
  obtain ⟨h₀, e⟩ := mem_twistedSupport_of_mem_support G A hA Q hAQ γ hQA hxv h₁
  refine ⟨h₁, h₀, ?_⟩
  have hb := (hc.2 x h₁ (AdjoinInverseChart.le_localizationAt A' q' hxA)).1
  have e' : twistedSpecialization G A hA Q hAQ γ ⟨x, h₀⟩ - (Q.η : Q.R →+* UntiltField Vp Q.ξ) ⟨x, h₁⟩ =
      ((characterValue (teichmullerUnits Q γ) v : UntiltField Vp Q.ξ) - 1) * Q.η ⟨x, h₁⟩ := by rw [e]; ring
  rw [e', (hC Q.ξ Q.dist).2.2.1]
  exact mul_lt_one_of_nonneg_of_lt_one_left zero_le (untiltFieldNorm_characterValue_sub_one_lt_one hC Q γ hγ v) hb

theorem isCenter_of_isCenter_twistedPoint (hC : UntiltFieldIsValued Vp) (hQA : Q.R ∈ spec A) (hγ : ∀ i, Vp.v ((γ i : O) - 1) < 1)
    {Asp : PointSpace k K'} (hInv : G.IsCoveredByHomogeneousCharts Asp) {R : Subalgebra k K'} (hR : R ∈ Asp)
    (hc : IsCenter (twistedPoint G A hA Q hAQ γ) R) : IsCenter Q R := by
  obtain ⟨A', -, hA'i, hRA', -⟩ := hInv R hR
  obtain ⟨q', hq', rfl⟩ := hRA'
  rw [isCenter_iff_isCenteredAt] at hc ⊢
  change IsCentredAt (twistedSupport G A hA Q hAQ γ) (twistedSpecialization G A hA Q hAQ γ) _ at hc
  refine isCentredAt_of_norm_sub_lt_one hC Q.dist (twistedSpecialization G A hA Q hAQ γ) (Q.η : Q.R →+* UntiltField Vp Q.ξ) (fun x => Q.ker x) hq'
    (norm_sub_lt_one_of_forall_piece G hC Q.dist hA'i _ _ fun v x hxA hxv => ?_) hc
  have h₀ : x ∈ twistedSupport G A hA Q hAQ γ := hc.1 (AdjoinInverseChart.le_localizationAt A' q' hxA)
  have h₁ : x ∈ Q.R := mem_support_of_mem_twistedSupport G A hA Q hAQ γ hQA hxv h₀
  obtain ⟨h₀', e⟩ := mem_twistedSupport_of_mem_support G A hA Q hAQ γ hQA hxv h₁
  refine ⟨h₀, h₁, ?_⟩
  have hb := (hc.2 x h₀ (AdjoinInverseChart.le_localizationAt A' q' hxA)).1
  rw [e, (hC Q.ξ Q.dist).2.2.1, untiltFieldNorm_characterValue hC Q γ v, one_mul] at hb
  have e' : (Q.η : Q.R →+* UntiltField Vp Q.ξ) ⟨x, h₁⟩ - twistedSpecialization G A hA Q hAQ γ ⟨x, h₀⟩ =
      -(((characterValue (teichmullerUnits Q γ) v : UntiltField Vp Q.ξ) - 1) * Q.η ⟨x, h₁⟩) := by rw [e]; ring
  rw [e', untiltFieldNorm_neg hC Q.dist, (hC Q.ξ Q.dist).2.2.1]
  exact mul_lt_one_of_nonneg_of_lt_one_left zero_le (untiltFieldNorm_characterValue_sub_one_lt_one hC Q γ hγ v) hb

end

end TwistedMoveLift.TeichmullerTwist

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
