import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.CommonWittLiftExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.CommonWittLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.LocalSubalgebras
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
variable (ι : K →ₐ[Λ] K') {N : ℕ} (z : Fin N → K') (hz : AlgebraicIndependent ι.toRingHom.fieldRange z)
  {R : Subalgebra Λ K} {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ K t} {P' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ K' t} {Q : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ K t}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift.hasCommonWittLift_extension_of_mem_localizationAt [IsDomain (UntiltRing Vp Q.ξ)] (a : Fin N → WittVector p O) (hr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.UntiltPointRestriction.IsRestriction ι P' P)
    (hs : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.HasSameGeometricCenter P Q R) {Qp : Ideal (Algebra.adjoin Λ (ι '' (R : Set K) ∪ Set.range z))} (hQp : Qp.IsPrime)
    (hc' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P' (localizationAt _ Qp)) (h1 : ∀ i, z i ∈ P'.R) (ha : ∀ i, wittImage Vp P'.ξ (a i) = P'.η ⟨z i, h1 i⟩)
    {f : K'} (hf : f ∈ localizationAt _ Qp) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift.HasCommonWittLift P' (ResidueEvaluation.extension ι z Q (fun i => wittImage Vp Q.ξ (a i)) hz) f := by
  obtain ⟨x, y, hy, rfl⟩ := (HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.mem_localizationAt_iff hQp).1 hf
  have gx := hasCommonWittLift_extension_of_mem_adjoin ι z hz a hr hs h1 ha x.2
  have gy := hasCommonWittLift_extension_of_mem_adjoin ι z hz a hr hs h1 ha y.2
  have hyU : IsUnitIn (localizationAt _ Qp) (y : K') :=
    ⟨HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.le_localizationAt _ _ y.2, HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.coe_ne_zero_of_notMem hy, (HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.mem_localizationAt_iff hQp).2 ⟨1, y, hy, by simp⟩⟩
  have hyP := hc'.1 (HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.le_localizationAt _ _ y.2)
  have gyi := hasCommonWittLift_inv gy hyP (hc'.1 hyU.2.2) (untiltFieldNorm_eval_eq_one_of_isUnitIn hc' hyU hyP)
  rw [div_eq_mul_inv]
  exact hasCommonWittLift_mul gx gyi

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift
