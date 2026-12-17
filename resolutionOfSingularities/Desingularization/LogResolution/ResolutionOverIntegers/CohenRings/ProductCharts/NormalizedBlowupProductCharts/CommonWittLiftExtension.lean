import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.CommonWittLiftInverse
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.CommonWittLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.RestrictionOfUntiltPoints
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupLocal end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupLocal

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] {mm : ℕ} {t : Fin mm → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift.seminorm_eq_untiltFieldNorm_eval {L : Type u} [Field L] [Algebra Λ L] (P : UntiltPoint Vp Λ L t) {f : L} (h : f ∈ P.R) :
    P.seminorm f = (untiltFieldNorm Vp P.ξ (P.η ⟨f, h⟩) : ℝ) := by
  unfold UntiltPoint.seminorm
  rw [dif_pos h]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift.untiltFieldNorm_eval_le_one_of_isCenter {L : Type u} [Field L] [Algebra Λ L] {P : UntiltPoint Vp Λ L t} {R : Subalgebra Λ L}
    (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R) {f : L} (hf : f ∈ R) (h : f ∈ P.R) : untiltFieldNorm Vp P.ξ (P.η ⟨f, h⟩) ≤ 1 := by
  have hle := (hc.2 f hf).1
  rw [seminorm_eq_untiltFieldNorm_eval P h] at hle
  exact_mod_cast hle

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift.untiltFieldNorm_eval_eq_one_of_isUnitIn {L : Type u} [Field L] [Algebra Λ L] {P : UntiltPoint Vp Λ L t} {R : Subalgebra Λ L}
    (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R) {f : L} (hf : IsUnitIn R f) (h : f ∈ P.R) : untiltFieldNorm Vp P.ξ (P.η ⟨f, h⟩) = 1 := by
  have h1 := (hc.2 f hf.1).1
  have h2 : ¬ P.seminorm f < 1 := fun hl => ((hc.2 f hf.1).2.mp hl) hf
  rw [seminorm_eq_untiltFieldNorm_eval P h] at h1 h2
  have heq : (untiltFieldNorm Vp P.ξ (P.η ⟨f, h⟩) : ℝ) = 1 := le_antisymm h1 (not_lt.mp h2)
  exact_mod_cast heq

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift.isCloseToTeichmuller_embedding_of_isRestriction {P' : UntiltPoint Vp Λ K' t} {P : UntiltPoint Vp Λ K t} {ι : K →ₐ[Λ] K'} (hr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.UntiltPointRestriction.IsRestriction ι P' P) {m : K} {b : O}
    (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsCloseToTeichmuller P m b) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsCloseToTeichmuller P' (ι m) b := by
  obtain ⟨hm, hlt⟩ := h
  have hm' := LiftConstOnBlowupTransfer.mem_of_isRestriction hr hm
  exact ⟨hm', by rw [← LiftConstOnBlowupTransfer.untiltFieldNorm_sub_eq_of_isRestriction hr m hm hm']; exact hlt⟩

variable (ι : K →ₐ[Λ] K') {N : ℕ} (z : Fin N → K') (hz : AlgebraicIndependent ι.toRingHom.fieldRange z)
  {R : Subalgebra Λ K} {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ K t} {P' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ K' t} {Q : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ K t} [IsDomain (UntiltRing Vp Q.ξ)]
  (c : Fin N → UntiltField Vp Q.ξ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift.hasCommonWittLift_extension_embedding (hr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.UntiltPointRestriction.IsRestriction ι P' P) (hs : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.HasSameGeometricCenter P Q R) {r : K} (hrR : r ∈ R) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift.HasCommonWittLift P' (ResidueEvaluation.extension ι z Q c hz) (ι r) := by
  have hP := hs.1.1 hrR
  have hQ := hs.2.1.1 hrR
  obtain ⟨a, ha⟩ := exists_wittImage_eq_of_untiltFieldNorm_le_one P.dist (untiltFieldNorm_eval_le_one_of_isCenter hs.1 hrR hP)
  refine ⟨LiftConstOnBlowupTransfer.mem_of_isRestriction hr hP, ResidueEvaluation.map_mem_extensionSupport ι z Q c hz hQ, a, LiftConstOnBlowupTransfer.algebraMap_eq_of_isRestriction hr r hP _ a ha, ?_⟩
  show untiltFieldNorm Vp Q.ξ (ResidueEvaluation.extensionResidueMap ι z Q c hz ⟨ι r, _⟩ - wittImage Vp Q.ξ a) < 1
  rw [ResidueEvaluation.extensionResidueMap_apply_map ι z Q c hz hQ]
  exact hs.2.2 r hP hQ hrR a ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift.hasCommonWittLift_extension_adjoinedElement (a : Fin N → WittVector p O) (i : Fin N) (h1 : z i ∈ P'.R)
    (ha : wittImage Vp P'.ξ (a i) = P'.η ⟨z i, h1⟩) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift.HasCommonWittLift P' (ResidueEvaluation.extension ι z Q (fun i => wittImage Vp Q.ξ (a i)) hz) (z i) := by
  have hm := ResidueEvaluation.evalAt_mem_extensionSupport ι z Q (fun i => wittImage Vp Q.ξ (a i)) hz (X i)
  rw [ResidueEvaluation.evalAt_X] at hm
  refine ⟨h1, hm, a i, ha, ?_⟩
  have e : (⟨z i, hm⟩ : ResidueEvaluation.extensionSupport ι z Q (fun i => wittImage Vp Q.ξ (a i)) hz) =
      ⟨_, ResidueEvaluation.evalAt_mem_extensionSupport ι z Q (fun i => wittImage Vp Q.ξ (a i)) hz (X i)⟩ := Subtype.ext (ResidueEvaluation.evalAt_X ι z Q i).symm
  show untiltFieldNorm Vp Q.ξ (ResidueEvaluation.extensionResidueMap ι z Q _ hz ⟨z i, hm⟩ - wittImage Vp Q.ξ (a i)) < 1
  rw [e, ResidueEvaluation.extensionResidueMap_evalAt, ResidueEvaluation.evalResidues_X, sub_self, ((ChartDistanceProperties.untiltFieldIsValued Vp Q.ξ Q.dist).2.2.2.2.1 0).mpr rfl]
  exact zero_lt_one

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift.hasCommonWittLift_extension_of_mem_adjoin (a : Fin N → WittVector p O) (hr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.UntiltPointRestriction.IsRestriction ι P' P) (hs : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.HasSameGeometricCenter P Q R)
    (h1 : ∀ i, z i ∈ P'.R) (ha : ∀ i, wittImage Vp P'.ξ (a i) = P'.η ⟨z i, h1 i⟩) {f : K'}
    (hf : f ∈ Algebra.adjoin Λ (ι '' (R : Set K) ∪ Set.range z)) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift.HasCommonWittLift P' (ResidueEvaluation.extension ι z Q (fun i => wittImage Vp Q.ξ (a i)) hz) f := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨r, hrR, rfl⟩ | ⟨i, rfl⟩
    · exact hasCommonWittLift_extension_embedding ι z hz _ hr hs hrR
    · exact hasCommonWittLift_extension_adjoinedElement ι z hz a i (h1 i) (ha i)
  | algebraMap r =>
    rw [← ι.commutes r]
    exact hasCommonWittLift_extension_embedding ι z hz _ hr hs (R.algebraMap_mem r)
  | add x y _ _ hx hy => exact hasCommonWittLift_add hx hy
  | mul x y _ _ hx hy => exact hasCommonWittLift_mul hx hy

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift
