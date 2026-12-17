import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.CommonWittLiftLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.NormalizedBlowupCenters
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.LiftedBlowupCenter
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.LiftedBlowupPullback
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.HomogeneousBlowupNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.StrictNormalCrossingsPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.UntiltNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableBlowupWindow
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
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.UnitBallSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.RegularLocalizationPolynomial
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.GaussNormAndLiesOver
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.AlgebraicIndependenceEvaluation
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupLocal end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupLocal
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
variable {Λ K' : Type u} [CommRing Λ] [Field K'] [Algebra Λ K'] {mm : ℕ} {t : Fin mm → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift.constantCoeff_sub_mem_span_of_quotient_mk_eq {ξ : WittVector p O} {ϖ : O} (hξ : WittVector.constantCoeff ξ ∈ Ideal.span {ϖ})
    {w w' : WittVector p O} (h : Ideal.Quotient.mk (Ideal.span {ξ}) w = Ideal.Quotient.mk _ w') :
    WittVector.constantCoeff w - WittVector.constantCoeff w' ∈ Ideal.span {ϖ} := by
  rw [Ideal.Quotient.eq] at h
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 h
  rw [← map_sub, ← hd, map_mul]
  exact Ideal.mul_mem_left _ _ hξ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift.quotient_mk_eq_of_wittImage_eq {ξ : WittVector p O} (hξ : IsDistinguished Vp ξ) {a b : WittVector p O} (h : wittImage Vp ξ a = wittImage Vp ξ b) :
    Ideal.Quotient.mk (Ideal.span {ξ}) a = Ideal.Quotient.mk _ b := by
  have : IsDomain (UntiltRing Vp ξ) := (ChartDistanceProperties.untiltFieldIsValued Vp ξ hξ).2.1
  exact IsFractionRing.injective (UntiltRing Vp ξ) (UntiltField Vp ξ) h

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift.HasCongruentWittLifts (ϖ : O) (P' Q' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ K' t) (f : K') : Prop :=
  ∃ (h1 : f ∈ P'.R) (h2 : f ∈ Q'.R) (wP wQ : WittVector p O), wittImage Vp P'.ξ wP = P'.η ⟨f, h1⟩ ∧
    wittImage Vp Q'.ξ wQ = Q'.η ⟨f, h2⟩ ∧ WittVector.constantCoeff wP - WittVector.constantCoeff wQ ∈ Ideal.span {ϖ}

variable {ϖ : O} {P' Q' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ K' t}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift.hasCongruentWittLifts_add {f g : K'} (hf : HasCongruentWittLifts ϖ P' Q' f) (hg : HasCongruentWittLifts ϖ P' Q' g) : HasCongruentWittLifts ϖ P' Q' (f + g) := by
  obtain ⟨h1, h2, wP, wQ, eP, eQ, hw⟩ := hf
  obtain ⟨g1, g2, vP, vQ, fP, fQ, hv⟩ := hg
  refine ⟨P'.R.add_mem h1 g1, Q'.R.add_mem h2 g2, wP + vP, wQ + vQ, ?_, ?_, ?_⟩
  · rw [← wittImage_add, eP, fP]; exact (map_add P'.η ⟨f, h1⟩ ⟨g, g1⟩).symm
  · rw [← wittImage_add, eQ, fQ]; exact (map_add Q'.η ⟨f, h2⟩ ⟨g, g2⟩).symm
  · have e : WittVector.constantCoeff (wP + vP) - WittVector.constantCoeff (wQ + vQ) =
        (WittVector.constantCoeff wP - WittVector.constantCoeff wQ) +
          (WittVector.constantCoeff vP - WittVector.constantCoeff vQ) := by
      simp only [map_add]; ring
    rw [e]; exact Ideal.add_mem _ hw hv

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift.hasCongruentWittLifts_mul {f g : K'} (hf : HasCongruentWittLifts ϖ P' Q' f) (hg : HasCongruentWittLifts ϖ P' Q' g) : HasCongruentWittLifts ϖ P' Q' (f * g) := by
  obtain ⟨h1, h2, wP, wQ, eP, eQ, hw⟩ := hf
  obtain ⟨g1, g2, vP, vQ, fP, fQ, hv⟩ := hg
  refine ⟨P'.R.mul_mem h1 g1, Q'.R.mul_mem h2 g2, wP * vP, wQ * vQ, ?_, ?_, ?_⟩
  · rw [← wittImage_mul, eP, fP]; exact (map_mul P'.η ⟨f, h1⟩ ⟨g, g1⟩).symm
  · rw [← wittImage_mul, eQ, fQ]; exact (map_mul Q'.η ⟨f, h2⟩ ⟨g, g2⟩).symm
  · have e : WittVector.constantCoeff (wP * vP) - WittVector.constantCoeff (wQ * vQ) =
        WittVector.constantCoeff wP * (WittVector.constantCoeff vP - WittVector.constantCoeff vQ) +
          (WittVector.constantCoeff wP - WittVector.constantCoeff wQ) * WittVector.constantCoeff vQ := by
      simp only [map_mul]; ring
    rw [e]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hv) (Ideal.mul_mem_right _ _ hw)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift.hasCongruentWittLifts_inv (hP0 : WittVector.constantCoeff P'.ξ ∈ Ideal.span {ϖ})
    (hQ0 : WittVector.constantCoeff Q'.ξ ∈ Ideal.span {ϖ}) {y : K'} (hy : HasCongruentWittLifts ϖ P' Q' y) (hy0 : y ≠ 0)
    (i1 : y⁻¹ ∈ P'.R) (i2 : y⁻¹ ∈ Q'.R) (n1 : untiltFieldNorm Vp P'.ξ (P'.η ⟨y⁻¹, i1⟩) ≤ 1)
    (n2 : untiltFieldNorm Vp Q'.ξ (Q'.η ⟨y⁻¹, i2⟩) ≤ 1) : HasCongruentWittLifts ϖ P' Q' y⁻¹ := by
  obtain ⟨h1, h2, wP, wQ, eP, eQ, hw⟩ := hy
  obtain ⟨vP, fP⟩ := exists_wittImage_eq_of_untiltFieldNorm_le_one P'.dist n1
  obtain ⟨vQ, fQ⟩ := exists_wittImage_eq_of_untiltFieldNorm_le_one Q'.dist n2
  have kP : wittImage Vp P'.ξ (wP * vP) = wittImage Vp P'.ξ 1 := by
    rw [← wittImage_mul, eP, fP, ← map_mul]
    have e1 : (⟨y, h1⟩ * ⟨y⁻¹, i1⟩ : P'.R) = 1 := Subtype.ext (mul_inv_cancel₀ hy0)
    rw [e1, map_one, wittImage, map_one, map_one]
  have kQ : wittImage Vp Q'.ξ (wQ * vQ) = wittImage Vp Q'.ξ 1 := by
    rw [← wittImage_mul, eQ, fQ, ← map_mul]
    have e1 : (⟨y, h2⟩ * ⟨y⁻¹, i2⟩ : Q'.R) = 1 := Subtype.ext (mul_inv_cancel₀ hy0)
    rw [e1, map_one, wittImage, map_one, map_one]
  have mP := constantCoeff_sub_mem_span_of_quotient_mk_eq hP0 (quotient_mk_eq_of_wittImage_eq P'.dist kP)
  have mQ := constantCoeff_sub_mem_span_of_quotient_mk_eq hQ0 (quotient_mk_eq_of_wittImage_eq Q'.dist kQ)
  rw [map_mul, map_one] at mP mQ
  refine ⟨i1, i2, vP, vQ, fP, fQ, ?_⟩
  have e : WittVector.constantCoeff vP - WittVector.constantCoeff vQ =
      -(WittVector.constantCoeff vP * WittVector.constantCoeff vQ) *
        (WittVector.constantCoeff wP - WittVector.constantCoeff wQ) +
      WittVector.constantCoeff vQ * (WittVector.constantCoeff wP * WittVector.constantCoeff vP - 1) -
      WittVector.constantCoeff vP * (WittVector.constantCoeff wQ * WittVector.constantCoeff vQ - 1) := by ring
  rw [e]
  exact Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hw) (Ideal.mul_mem_left _ _ mP))
    (Ideal.mul_mem_left _ _ mQ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift.exists_algebraMap_untiltRing_eq_eval (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ K' t) {R : Subalgebra Λ K'} (hc : IsCenter P R) (x : R) :
    ∃ y : UntiltRing Vp P.ξ, algebraMap _ (UntiltField Vp P.ξ) y = P.η (Subalgebra.inclusion hc.1 x) := by
  apply ((ChartDistanceProperties.untiltFieldIsValued Vp _ P.dist).2.2.2.2.2.2 _).1
  have h := (hc.2 x x.2).1
  rw [seminorm_eq_untiltFieldNorm_eval P (hc.1 x.2)] at h
  exact_mod_cast h

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift.integralResidueMap (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ K' t) {R : Subalgebra Λ K'} (hc : IsCenter P R) : R →+* UntiltRing Vp P.ξ :=
  have inj : Function.Injective (algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ)) := by
    have : IsDomain (UntiltRing Vp P.ξ) := (ChartDistanceProperties.untiltFieldIsValued Vp _ P.dist).2.1
    exact IsFractionRing.injective _ _
  { toFun := fun x => Classical.choose (exists_algebraMap_untiltRing_eq_eval P hc x)
    map_one' := inj (by rw [Classical.choose_spec (exists_algebraMap_untiltRing_eq_eval P hc 1), map_one, map_one, map_one])
    map_mul' := fun x y => inj (by
      rw [Classical.choose_spec (exists_algebraMap_untiltRing_eq_eval P hc (x * y)), map_mul, map_mul, map_mul,
        Classical.choose_spec (exists_algebraMap_untiltRing_eq_eval P hc x), Classical.choose_spec (exists_algebraMap_untiltRing_eq_eval P hc y)])
    map_zero' := inj (by rw [Classical.choose_spec (exists_algebraMap_untiltRing_eq_eval P hc 0), map_zero, map_zero, map_zero])
    map_add' := fun x y => inj (by
      rw [Classical.choose_spec (exists_algebraMap_untiltRing_eq_eval P hc (x + y)), map_add, map_add, map_add,
        Classical.choose_spec (exists_algebraMap_untiltRing_eq_eval P hc x), Classical.choose_spec (exists_algebraMap_untiltRing_eq_eval P hc y)]) }

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift.algebraMap_integralResidueMap (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ K' t) {R : Subalgebra Λ K'} (hc : IsCenter P R) (x : R)
    (h : (x : K') ∈ P.R) : algebraMap _ (UntiltField Vp P.ξ) (integralResidueMap P hc x) = P.η ⟨x, h⟩ :=
  Classical.choose_spec (exists_algebraMap_untiltRing_eq_eval P hc x)

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] {mm : ℕ} {t : Fin mm → Λ}
variable (ι : K →ₐ[Λ] K') {N : ℕ} (z : Fin N → K') (hz : AlgebraicIndependent ι.toRingHom.fieldRange z)
  {R : Subalgebra Λ K} {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ K t} {P' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ K' t} {Q : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ K t}

include hz in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift.exists_isRestriction_sameGeometricCenter_with_wittLifts (hr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.UntiltPointRestriction.IsRestriction ι P' P) (hs : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.HasSameGeometricCenter P Q R)
    {Qp : Ideal (Algebra.adjoin Λ (ι '' (R : Set K) ∪ Set.range z))} (hQp : Qp.IsPrime)
    (hc' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P' (localizationAt _ Qp)) :
    ∃ Q' : UntiltPoint Vp Λ K' t, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.UntiltPointRestriction.IsRestriction ι Q' Q ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.HasSameGeometricCenter P' Q' (localizationAt _ Qp) ∧
      (∀ u, IsUnitIn (localizationAt _ Qp) u → ∀ (m₀ : K) (b : O), b ≠ 0 → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsCloseToTeichmuller P m₀ b → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsCloseToTeichmuller Q m₀ b →
        ∃ b' : O, b' ≠ 0 ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsCloseToTeichmuller P' (u * ι m₀) b' ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsCloseToTeichmuller Q' (u * ι m₀) b') ∧
      ∃ a : Fin N → WittVector p O, (∀ i (h : z i ∈ P'.R), wittImage Vp P'.ξ (a i) = P'.η ⟨z i, h⟩) ∧
        ∀ i (h : z i ∈ Q'.R), wittImage Vp Q'.ξ (a i) = Q'.η ⟨z i, h⟩ := by
  have : IsDomain (UntiltRing Vp Q.ξ) := (ChartDistanceProperties.untiltFieldIsValued Vp Q.ξ Q.dist).2.1
  have hzL : ∀ i, z i ∈ localizationAt _ Qp := fun i => HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.le_localizationAt _ _ (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))
  have h1 : ∀ i, z i ∈ P'.R := fun i => hc'.1 (hzL i)
  choose a ha using fun i => exists_wittImage_eq_of_untiltFieldNorm_le_one P'.dist (untiltFieldNorm_eval_le_one_of_isCenter hc' (hzL i) (h1 i))
  have G : ∀ f ∈ localizationAt _ Qp, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift.HasCommonWittLift P' (ResidueEvaluation.extension ι z Q (fun i => wittImage Vp Q.ξ (a i)) hz) f :=
    fun f hf => hasCommonWittLift_extension_of_mem_localizationAt ι z hz a hr hs hQp hc' h1 ha hf
  have hLQ : localizationAt _ Qp ≤ (ResidueEvaluation.extension ι z Q (fun i => wittImage Vp Q.ξ (a i)) hz).R := fun f hf => by
    obtain ⟨_, h2, _⟩ := G f hf; exact h2
  have hcQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter (ResidueEvaluation.extension ι z Q (fun i => wittImage Vp Q.ξ (a i)) hz) (localizationAt _ Qp) := by
    refine ⟨hLQ, fun f hf => ?_⟩
    have h2 := hLQ hf
    have hP1 := hc'.1 hf
    rw [seminorm_eq_untiltFieldNorm_eval _ h2]
    refine ⟨by exact_mod_cast untiltFieldNorm_eval_le_one_of_hasCommonWittLift (G f hf) h2, ?_⟩
    rw [← (hc'.2 f hf).2, seminorm_eq_untiltFieldNorm_eval P' hP1]
    have := eval_norm_lt_one_iff_of_hasCommonWittLift (G f hf) hP1 h2
    exact_mod_cast this
  have hrQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.UntiltPointRestriction.IsRestriction ι (ResidueEvaluation.extension ι z Q (fun i => wittImage Vp Q.ξ (a i)) hz) Q :=
    ⟨rfl, ResidueEvaluation.support_eq_comap_extensionSupport ι z Q _ hz, fun x hx hx' => (ResidueEvaluation.extensionResidueMap_apply_map ι z Q _ hz hx hx').symm⟩
  refine ⟨ResidueEvaluation.extension ι z Q (fun i => wittImage Vp Q.ξ (a i)) hz, hrQ,
    ⟨hc', hcQ, fun f hP hQ hf a' ha' => norm_eval_sub_wittImage_lt_one_of_hasCommonWittLift (G f hf) hP hQ a' ha'⟩, ?_, a, fun i h => ha i, fun i h => ?_⟩
  · intro u hu m₀ b hb hPm hQm
    exact isCloseToTeichmuller_mul_of_hasCommonWittLift (G u hu.1) (fun h => untiltFieldNorm_eval_eq_one_of_isUnitIn hc' hu h) hb (isCloseToTeichmuller_embedding_of_isRestriction hr hPm) (isCloseToTeichmuller_embedding_of_isRestriction hrQ hQm)
  · have hio : ResidueEvaluation.evalAt ι z Q (X i) = z i := ResidueEvaluation.evalAt_X ι z Q i
    have key := ResidueEvaluation.extensionResidueMap_evalAt ι z Q (fun i => wittImage Vp Q.ξ (a i)) hz (X i)
    rw [ResidueEvaluation.evalResidues_X] at key
    refine key.symm.trans ?_
    exact congrArg (ResidueEvaluation.extensionResidueMap ι z Q (fun i => wittImage Vp Q.ξ (a i)) hz)
      (Subtype.ext hio : (⟨_, ResidueEvaluation.evalAt_mem_extensionSupport ι z Q (fun i => wittImage Vp Q.ξ (a i)) hz (X i)⟩ :
        ResidueEvaluation.extensionSupport ι z Q (fun i => wittImage Vp Q.ξ (a i)) hz) = ⟨z i, h⟩)

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] {mm : ℕ} {t : Fin mm → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift.untiltRingNorm_integralResidueMap_le_of_mem_span {X : UntiltPoint Vp Λ K' t} {R' : Subalgebra Λ K'} (hcX : IsCenter X R') {S : Set K'} {ϖ : O}
    (hS : ∀ s ∈ S, ∃ h : s ∈ X.R, untiltFieldNorm Vp X.ξ (X.η ⟨s, h⟩) ≤ Vp.v ϖ) {J : IdealSheaf Λ K'} (hJ : J R' = spanIn R' S) :
    ∀ x ∈ Ideal.span {x : R' | (x : K') ∈ J R'}, untiltRingNorm Vp X.ξ (integralResidueMap X hcX x) ≤ Vp.v ϖ := by
  have hCy := ChartDistanceProperties.untiltFieldIsValued Vp X.ξ X.dist
  let φ : R' →+* UntiltField Vp X.ξ := X.η.comp (Subalgebra.inclusion hcX.1)
  have nO : ∀ x : R', untiltRingNorm Vp X.ξ (integralResidueMap X hcX x) = untiltFieldNorm Vp X.ξ (φ x) := fun x => by
    rw [← hCy.2.2.2.2.2.1, algebraMap_integralResidueMap X hcX x (hcX.1 x.2)]; rfl
  have le1 : ∀ x : R', untiltFieldNorm Vp X.ξ (φ x) ≤ 1 := fun x => untiltFieldNorm_eval_le_one_of_isCenter hcX x.2 (hcX.1 x.2)
  have hspan : ∀ y ∈ Submodule.span R' S, ∃ h : y ∈ X.R, untiltFieldNorm Vp X.ξ (X.η ⟨y, h⟩) ≤ Vp.v ϖ := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact hS y hy
    | zero =>
      refine ⟨zero_mem _, ?_⟩
      rw [show (⟨0, zero_mem _⟩ : X.R) = 0 from rfl, map_zero, (hCy.2.2.2.2.1 0).2 rfl]; positivity
    | add y w _ _ h1 h2 =>
      obtain ⟨a1, b1⟩ := h1
      obtain ⟨a2, b2⟩ := h2
      refine ⟨add_mem a1 a2, ?_⟩
      rw [show (⟨y + w, add_mem a1 a2⟩ : X.R) = ⟨y, a1⟩ + ⟨w, a2⟩ from rfl, map_add]
      exact (untiltFieldNorm_add_le_max X.dist _ _).trans (max_le b1 b2)
    | smul r y _ h =>
      obtain ⟨a1, b1⟩ := h
      have hr : (r : K') ∈ X.R := hcX.1 r.2
      have e : r • y = (r : K') * y := Subalgebra.smul_def r y
      have hm : r • y ∈ X.R := by rw [e]; exact X.R.mul_mem hr a1
      refine ⟨hm, ?_⟩
      have e2 : (⟨r • y, hm⟩ : X.R) = ⟨(r : K'), hr⟩ * ⟨y, a1⟩ := Subtype.ext e
      rw [e2, map_mul, untiltFieldNorm_mul X.dist]
      calc _ ≤ 1 * Vp.v ϖ := mul_le_mul' (untiltFieldNorm_eval_le_one_of_isCenter hcX r.2 hr) b1
        _ = Vp.v ϖ := one_mul _
  intro x hx
  rw [nO]
  induction hx using Submodule.span_induction with
  | mem x hx =>
    have hx' : (x : K') ∈ Submodule.span R' S := by
      have h := hx
      simp only [Set.mem_ofPred_eq, hJ] at h
      exact h
    obtain ⟨h, hb⟩ := hspan _ hx'
    exact hb
  | zero => rw [map_zero, (hCy.2.2.2.2.1 0).2 rfl]; positivity
  | add x y _ _ h1 h2 => rw [map_add]; exact (untiltFieldNorm_add_le_max X.dist _ _).trans (max_le h1 h2)
  | smul r x _ h =>
    rw [smul_eq_mul, map_mul, untiltFieldNorm_mul X.dist]
    calc _ ≤ 1 * Vp.v ϖ := mul_le_mul' (le1 r) h
      _ = Vp.v ϖ := one_mul _

variable (ι : K →ₐ[Λ] K') {N : ℕ} (z : Fin N → K')

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift.nearAt_localizationAt_of_nearAt {P Q : UntiltPoint Vp Λ K t} {P' Q' : UntiltPoint Vp Λ K' t}
    (hrP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.UntiltPointRestriction.IsRestriction ι P' P) (hrQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.UntiltPointRestriction.IsRestriction ι Q' Q) {R : Subalgebra Λ K}
    {Qp : Ideal (Algebra.adjoin Λ (ι '' (R : Set K) ∪ Set.range z))} (hQp : Qp.IsPrime)
    (hcP : IsCenter P R) (hcQ : IsCenter Q R)
    (hcP' : IsCenter P' (localizationAt _ Qp)) (hcQ' : IsCenter Q' (localizationAt _ Qp))
    (a : Fin N → WittVector p O) (hzP : ∀ i (h : z i ∈ P'.R), wittImage Vp P'.ξ (a i) = P'.η ⟨z i, h⟩)
    (hzQ : ∀ i (h : z i ∈ Q'.R), wittImage Vp Q'.ξ (a i) = Q'.η ⟨z i, h⟩)
    {π : IdealSheaf Λ K} {π' : IdealSheaf Λ K'} (hπR : π R ⊆ R)
    (hπ' : π' (localizationAt _ Qp) = spanIn (localizationAt _ Qp) (ι '' π R))
    (hN : NearAt π R P Q) : NearAt π' (localizationAt _ Qp) P' Q' := by
  obtain ⟨hξP, hRP, hηP⟩ := hrP
  obtain ⟨hξQ, hRQ, hηQ⟩ := hrQ
  cases P with | mk ξP dP RP ηP0 kP aP bdP =>
  cases Q with | mk ξQ dQ RQ ηQ0 kQ aQ bdQ =>
  dsimp only at hξP hRP hηP hξQ hRQ hηQ
  subst hξP hξQ
  simp only [cast_eq] at hηP hηQ
  obtain ⟨ηP, ηQ, cP, cQ, ϖ, hϖ, bP, bQ, hw⟩ := hN
  have hP0 : WittVector.constantCoeff P'.ξ ∈ Ideal.span {ϖ} := by
    have h := hw 0 P'.ξ 0 (by rw [map_zero]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _))
      (by rw [map_zero, map_zero])
    rw [map_zero, sub_zero] at h; exact h
  have hQ0 : WittVector.constantCoeff Q'.ξ ∈ Ideal.span {ϖ} := by
    have h := hw 0 0 Q'.ξ (by rw [map_zero, map_zero])
      (by rw [map_zero]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _))
    rw [map_zero, zero_sub, Ideal.neg_mem_iff] at h; exact h
  have memP : ∀ r ∈ R, ι r ∈ P'.R := fun r hr => by
    have h : r ∈ RP := hcP.1 hr
    rw [hRP] at h; exact h
  have memQ : ∀ r ∈ R, ι r ∈ Q'.R := fun r hr => by
    have h : r ∈ RQ := hcQ.1 hr
    rw [hRQ] at h; exact h
  have valP : ∀ (r : K) (hr : r ∈ R), P'.η ⟨ι r, memP r hr⟩ = algebraMap _ (UntiltField Vp P'.ξ) (ηP ⟨r, hr⟩) := by
    intro r hr
    rw [cP ⟨r, hr⟩ (hcP.1 hr)]
    exact (hηP r (hcP.1 hr) (memP r hr)).symm
  have valQ : ∀ (r : K) (hr : r ∈ R), Q'.η ⟨ι r, memQ r hr⟩ = algebraMap _ (UntiltField Vp Q'.ξ) (ηQ ⟨r, hr⟩) := by
    intro r hr
    rw [cQ ⟨r, hr⟩ (hcQ.1 hr)]
    exact (hηQ r (hcQ.1 hr) (memQ r hr)).symm
  have E_iota : ∀ r ∈ R, HasCongruentWittLifts ϖ P' Q' (ι r) := by
    intro r hr
    obtain ⟨wP, ewP⟩ := Ideal.Quotient.mk_surjective (ηP ⟨r, hr⟩)
    obtain ⟨wQ, ewQ⟩ := Ideal.Quotient.mk_surjective (ηQ ⟨r, hr⟩)
    refine ⟨memP r hr, memQ r hr, wP, wQ, ?_, ?_, hw ⟨r, hr⟩ wP wQ ewP ewQ⟩
    · rw [valP r hr, ← ewP]
    · rw [valQ r hr, ← ewQ]
  have hzL : ∀ i, z i ∈ localizationAt _ Qp := fun i => HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.le_localizationAt _ _ (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))
  have E_z : ∀ i, HasCongruentWittLifts ϖ P' Q' (z i) := fun i =>
    ⟨hcP'.1 (hzL i), hcQ'.1 (hzL i), a i, a i, hzP i _, hzQ i _, by rw [sub_self]; exact zero_mem _⟩
  have E_B : ∀ x ∈ Algebra.adjoin Λ (ι '' (R : Set K) ∪ Set.range z), HasCongruentWittLifts ϖ P' Q' x := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨r, hr, rfl⟩ | ⟨i, rfl⟩
      · exact E_iota r hr
      · exact E_z i
    | algebraMap c =>
      rw [← ι.commutes c]; exact E_iota _ (R.algebraMap_mem c)
    | add x y _ _ hx hy => exact hasCongruentWittLifts_add hx hy
    | mul x y _ _ hx hy => exact hasCongruentWittLifts_mul hx hy
  have E_L : ∀ f ∈ localizationAt _ Qp, HasCongruentWittLifts ϖ P' Q' f := by
    intro f hf
    obtain ⟨x, y, hy, rfl⟩ := (HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.mem_localizationAt_iff hQp).1 hf
    have hyU : IsUnitIn (localizationAt _ Qp) (y : K') :=
      ⟨HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.le_localizationAt _ _ y.2, HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.coe_ne_zero_of_notMem hy, (HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.mem_localizationAt_iff hQp).2 ⟨1, y, hy, by simp⟩⟩
    rw [div_eq_mul_inv]
    exact hasCongruentWittLifts_mul (E_B x x.2) (hasCongruentWittLifts_inv hP0 hQ0 (E_B y y.2) hyU.2.1 (hcP'.1 hyU.2.2) (hcQ'.1 hyU.2.2)
      (untiltFieldNorm_eval_le_one_of_isCenter hcP' hyU.2.2 _) (untiltFieldNorm_eval_le_one_of_isCenter hcQ' hyU.2.2 _))
  have hNormLeVarpiP : ∀ s ∈ ι '' π R, ∃ h : s ∈ P'.R, untiltFieldNorm Vp P'.ξ (P'.η ⟨s, h⟩) ≤ Vp.v ϖ := by
    rintro _ ⟨g, hg, rfl⟩
    refine ⟨memP g (hπR hg), ?_⟩
    rw [valP g (hπR hg), (ChartDistanceProperties.untiltFieldIsValued Vp _ P'.dist).2.2.2.2.2.1]
    exact bP _ (Ideal.subset_span hg)
  have hNormLeVarpiQ : ∀ s ∈ ι '' π R, ∃ h : s ∈ Q'.R, untiltFieldNorm Vp Q'.ξ (Q'.η ⟨s, h⟩) ≤ Vp.v ϖ := by
    rintro _ ⟨g, hg, rfl⟩
    refine ⟨memQ g (hπR hg), ?_⟩
    rw [valQ g (hπR hg), (ChartDistanceProperties.untiltFieldIsValued Vp _ Q'.dist).2.2.2.2.2.1]
    exact bQ _ (Ideal.subset_span hg)
  refine ⟨integralResidueMap P' hcP', integralResidueMap Q' hcQ', fun x h => algebraMap_integralResidueMap P' hcP' x h, fun x h => algebraMap_integralResidueMap Q' hcQ' x h, ϖ, hϖ,
    untiltRingNorm_integralResidueMap_le_of_mem_span hcP' hNormLeVarpiP hπ', untiltRingNorm_integralResidueMap_le_of_mem_span hcQ' hNormLeVarpiQ hπ', ?_⟩
  intro f wP wQ hwP hwQ
  obtain ⟨h1, h2, vP, vQ, eP, eQ, hv⟩ := E_L f f.2
  have k1 : Ideal.Quotient.mk (Ideal.span {P'.ξ}) wP = Ideal.Quotient.mk _ vP := by
    apply quotient_mk_eq_of_wittImage_eq P'.dist
    show algebraMap _ _ (Ideal.Quotient.mk _ wP) = algebraMap _ _ (Ideal.Quotient.mk _ vP)
    rw [hwP, algebraMap_integralResidueMap P' hcP' f h1]; exact eP.symm
  have k2 : Ideal.Quotient.mk (Ideal.span {Q'.ξ}) wQ = Ideal.Quotient.mk _ vQ := by
    apply quotient_mk_eq_of_wittImage_eq Q'.dist
    show algebraMap _ _ (Ideal.Quotient.mk _ wQ) = algebraMap _ _ (Ideal.Quotient.mk _ vQ)
    rw [hwQ, algebraMap_integralResidueMap Q' hcQ' f h2]; exact eQ.symm
  have d1 := constantCoeff_sub_mem_span_of_quotient_mk_eq hP0 k1
  have d2 := constantCoeff_sub_mem_span_of_quotient_mk_eq hQ0 k2
  have e : WittVector.constantCoeff wP - WittVector.constantCoeff wQ =
      (WittVector.constantCoeff wP - WittVector.constantCoeff vP) +
        (WittVector.constantCoeff vP - WittVector.constantCoeff vQ) -
        (WittVector.constantCoeff wQ - WittVector.constantCoeff vQ) := by ring
  rw [e]; exact Ideal.sub_mem _ (Ideal.add_mem _ d1 hv) d2

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] {red : Λ →+* kb} {m : ℕ} {t : Fin m → Λ}
  {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {eqv : PointSpace Λ KV → Prop} {V : PointSpace Λ KV}
  {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : UntiltPointRel Vp Λ KV t}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.exists_lift_inUnitBall_of_isNoetherianLocal_of_descends (hM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.BoundaryMonomialDescendsAlongPolynomialLocalization.{u}) (hNL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.IsNoetherianLocalOnHomogeneousBlowups F V)
    (hstd : TiltStandingHypotheses Vp red F eqv V Tv r₀ om om)
    (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) {I : IdealSheaf Λ KV} (hI : IsMonomialRadiusStable F om V Tv V I)
    {P : UntiltPoint Vp Λ KV t} {P' : UntiltPoint Vp Λ yy.tiltData.Kh t} (hP : P ∈ boundaryPoints (Vp := Vp) (t := t) F V)
    (hr : UntiltPointRestriction.IsRestriction yy.tiltData.ι P' P) (hτ : ∃ τ : TiltPoint Vp kb yy.tiltData.Kb, yy.tiltData.T.Corresponds P' τ)
    (hP' : P' ∈ boundaryPoints (Vp := Vp) (t := t) yy.tiltData.T.F yy.tiltData.T.F.X)
    (hsnc : ∀ R ∈ normalizedBlowup V I, IsCenter P R → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R)
    (Q : UntiltPoint Vp Λ KV t) (hQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.InUnitBall (pullback F.X F.π) (normalizedBlowup V I) P Q) :
    ∃ Q' : UntiltPoint Vp Λ yy.tiltData.Kh t, UntiltPointRestriction.IsRestriction yy.tiltData.ι Q' Q ∧
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.InUnitBall (pullback yy.tiltData.T.F.X yy.tiltData.T.F.π) (normalizedBlowup yy.tiltData.T.F.X (liftIdeal yy I)) P' Q' := by
  obtain ⟨R, hR, hsg, hnear, hmono⟩ := hQ
  obtain ⟨-, R', hR', hc'⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.exists_isCenter_normalizedBlowup_of_corresponds hstd yy hI hP hr hτ hP'
  obtain ⟨hcom, N, z, Qp, hind, hQp, hR'eq⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.centerOnLiftedBlowupIsPolynomialLocalization hstd yy I hI P P' hP hr hP' R hR hsg.1 R' hR' hc'
  subst hR'eq
  obtain ⟨hπ, -, hπR, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.pullbackExtendsToLiftedBlowup yy I I hI hI R hR _ hR' hcom
  obtain ⟨hnoe, hloc⟩ := hNL I hI.1 hI.2.1 R hR
  have hπs : pullback F.X F.π R = spanIn R (pullback F.X F.π R) := by
    unfold pullback; rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.spanIn_spanIn]
  obtain ⟨Q', hrQ, hsg', hmv, a, hzP, hzQ⟩ := CommonWittLift.exists_isRestriction_sameGeometricCenter_with_wittLifts yy.tiltData.ι z hind hr hsg hQp hc'
  refine ⟨Q', hrQ, _, hR', hsg',
    CommonWittLift.nearAt_localizationAt_of_nearAt yy.tiltData.ι z hr hrQ hQp hsg.1 hsg.2.1 hsg'.1 hsg'.2.1 a hzP hzQ hπR hπ hnear, fun m hm hPm hQm => ?_⟩
  obtain ⟨u, hu, m₀, hm₀, rfl⟩ := hM Λ KV yy.tiltData.Kh yy.tiltData.ι R _ z Qp (pullback F.X F.π)
    (pullback yy.tiltData.T.F.X yy.tiltData.T.F.π) hnoe hloc hind hQp rfl hcom hπR hπs hπ (hsnc R hR hsg.1) m hm
  have h0P : m₀ ∈ P.R := hsg.1.1 hm₀.1
  have h0Q : m₀ ∈ Q.R := hsg.2.1.1 hm₀.1
  obtain ⟨b, hb, hPb, hQb⟩ := hmono m₀ hm₀ h0P h0Q
  obtain ⟨b', hb', ⟨_h1, s1⟩, ⟨_h2, s2⟩⟩ := hmv u hu m₀ b hb ⟨h0P, by exact_mod_cast hPb⟩ ⟨h0Q, by exact_mod_cast hQb⟩
  exact ⟨b', hb', by exact_mod_cast s1, by exact_mod_cast s2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.exists_lift_inUnitBall_of_normalizedBlowupProperties_of_descends [FaithfulSMul Λ KV] (hM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.BoundaryMonomialDescendsAlongPolynomialLocalization.{u}) (hN : NormalizedBlowupProperties Λ)
    (hstd : TiltStandingHypotheses Vp red F eqv V Tv r₀ om om)
    (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) (I : IdealSheaf Λ KV) (hI : IsMonomialRadiusStable F om V Tv V I)
    (P : UntiltPoint Vp Λ KV t) (P' : UntiltPoint Vp Λ yy.tiltData.Kh t) (hP : P ∈ boundaryPoints (Vp := Vp) (t := t) F V)
    (hr : UntiltPointRestriction.IsRestriction yy.tiltData.ι P' P) (hτ : ∃ τ : TiltPoint Vp kb yy.tiltData.Kb, yy.tiltData.T.Corresponds P' τ)
    (hP' : P' ∈ boundaryPoints (Vp := Vp) (t := t) yy.tiltData.T.F yy.tiltData.T.F.X)
    (hsnc : ∀ R ∈ normalizedBlowup V I, IsCenter P R → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R)
    (Q : UntiltPoint Vp Λ KV t) (hQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.InUnitBall (pullback F.X F.π) (normalizedBlowup V I) P Q) :
    ∃ Q' : UntiltPoint Vp Λ yy.tiltData.Kh t, UntiltPointRestriction.IsRestriction yy.tiltData.ι Q' Q ∧
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.InUnitBall (pullback yy.tiltData.T.F.X yy.tiltData.T.F.π) (normalizedBlowup yy.tiltData.T.F.X (liftIdeal yy I)) P' Q' :=
  exists_lift_inUnitBall_of_isNoetherianLocal_of_descends hM (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.isNoetherianLocalOnHomogeneousBlowups_of_tiltFrame hstd yy hN) hstd yy hI hP hr hτ hP' hsnc Q hQ

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization
