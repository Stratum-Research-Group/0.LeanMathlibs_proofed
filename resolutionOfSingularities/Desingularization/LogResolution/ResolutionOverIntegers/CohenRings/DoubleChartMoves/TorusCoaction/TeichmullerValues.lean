import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.UntiltCenterPredicates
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

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace RestrictionEvaluation

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.RestrictionEvaluation.eq_algebraMap_of_cast_eq {V : PerfectCompleteValuation p O} {ξ ξ' : WittVector p O} (h : ξ = ξ') (a : UntiltField V ξ') (w : WittVector p O)
    (e : algebraMap (UntiltRing V ξ) (UntiltField V ξ) (Ideal.Quotient.mk _ w) = cast (congrArg (UntiltField V) h.symm) a) :
    a = algebraMap (UntiltRing V ξ') (UntiltField V ξ') (Ideal.Quotient.mk _ w) := by
  subst h
  exact e.symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.RestrictionEvaluation.exists_eval_map_of_isRestriction {V : PerfectCompleteValuation p O} {Λ K K₂ : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K₂] [Algebra Λ K₂]
    {nt : ℕ} {t : Fin nt → Λ} {ι : K →ₐ[Λ] K₂} {Q' : UntiltPoint V Λ K₂ t} {Q : UntiltPoint V Λ K t} (hr : UntiltPointRestriction.IsRestriction ι Q' Q)
    {x : K} (hx : x ∈ Q.R) {w : WittVector p O}
    (hw : Q.η ⟨x, hx⟩ = algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ w)) :
    ∃ hx' : ι x ∈ Q'.R, Q'.η ⟨ι x, hx'⟩ = algebraMap (UntiltRing V Q'.ξ) (UntiltField V Q'.ξ) (Ideal.Quotient.mk _ w) := by
  obtain ⟨h, hR, hη⟩ := hr
  have hx' : ι x ∈ Q'.R := by
    have hx2 := hx
    rw [hR] at hx2
    exact hx2
  refine ⟨hx', eq_algebraMap_of_cast_eq h _ w ?_⟩
  rw [← hw]
  exact hη x hx hx'

end RestrictionEvaluation

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.existsTeichmullerValues_of_existsUnitValueOfUnitCoeff {Vp : PerfectCompleteValuation p O} (hR : ExistsUnitValueOfUnitCoeff Vp) : ExistsTeichmullerValuesWithUnitValue Vp := by
  classical
  intro Λ K _ _ _ mt t Q z σ _ H U hz hcoef hunit
  have hC := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp Q.ξ Q.dist
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp
  have hw : ∀ d, ∃ w : WittVector p O, ∀ h : H.coeff d ∈ Q.R,
      Q.η ⟨_, h⟩ = algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ) (Ideal.Quotient.mk _ w) := by
    intro d
    have hm : H.coeff d ∈ Q.R := hz.1 (hcoef d)
    have hv : Q.seminorm (H.coeff d) ≤ 1 := (hz.2 _ (hcoef d)).1
    have hv' : untiltFieldNorm Vp Q.ξ (Q.η ⟨_, hm⟩) ≤ 1 := by
      unfold UntiltPoint.seminorm at hv
      rw [dif_pos hm] at hv
      exact_mod_cast hv
    obtain ⟨x, hx⟩ := (hC.2.2.2.2.2.2 _).1 hv'
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨w, fun _ => hx.symm⟩
  choose w hw using hw
  obtain ⟨d0, hd0⟩ := hunit
  have hm0 : H.coeff d0 ∈ Q.R := hz.1 (hcoef d0)
  have hv0 : Q.seminorm (H.coeff d0) = 1 := by
    obtain ⟨h1, h2⟩ := hz.2 _ (hcoef d0)
    exact le_antisymm h1 (not_lt.mp fun h => (h2.mp h) hd0)
  have hw0 : Vp.v ((w d0).coeff 0) = 1 := by
    rw [← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormLaurent.untiltNorm_eq_one_iff hN Q.dist, ← hC.1 (w d0), ← hC.2.2.2.2.2.1,
      ← hw d0 hm0]
    unfold UntiltPoint.seminorm at hv0
    rw [dif_pos hm0] at hv0
    exact_mod_cast hv0
  have hd0s : d0 ∈ H.support := by
    rw [MvPolynomial.mem_support_iff]
    exact hd0.2.1
  set G : MvPolynomial σ O := ∑ d ∈ H.support, MvPolynomial.monomial d ((w d).coeff 0) with hG
  obtain ⟨c, hcU, hcG⟩ := hR σ G U ⟨d0, by
    rw [hG, MvPolynomial.coeff_sum]
    simpa [MvPolynomial.coeff_monomial, hd0s] using hw0⟩
  refine ⟨c, hcU, ?_⟩
  intro K₂ _ _ ι y Q' hr hy
  have hC' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp Q'.ξ Q'.dist
  have hmem : ∀ d, ∃ hx : ι (H.coeff d) ∈ Q'.R,
      Q'.η ⟨_, hx⟩ = algebraMap (UntiltRing Vp Q'.ξ) (UntiltField Vp Q'.ξ) (Ideal.Quotient.mk _ (w d)) :=
    fun d => RestrictionEvaluation.exists_eval_map_of_isRestriction hr (hz.1 (hcoef d)) (hw d _)
  choose hxd hηd using hmem
  choose hyi hηy using hy
  let f : Q'.R := ∑ d ∈ H.support, (⟨_, hxd d⟩ : Q'.R) * ∏ i, (⟨y i, hyi i⟩ : Q'.R) ^ d i
  have hf : (f : K₂) = MvPolynomial.eval₂ ι.toRingHom y H := by
    rw [MvPolynomial.eval₂_eq']
    simp [f]
  let W : WittVector p O := ∑ d ∈ H.support, w d * ∏ i, WittVector.teichmuller p (c i) ^ d i
  have hηf : Q'.η f = algebraMap (UntiltRing Vp Q'.ξ) (UntiltField Vp Q'.ξ) (Ideal.Quotient.mk _ W) := by
    simp only [f, W, map_sum, map_mul, map_prod, map_pow, hηd, hηy]
  have hGe : MvPolynomial.eval c G = W.coeff 0 := by
    rw [← WittVector.constantCoeff_apply]
    simp [hG, W, map_sum, map_mul, map_prod, map_pow, MvPolynomial.eval_monomial, Finsupp.prod_fintype,
      WittVector.constantCoeff_apply]
  rw [← hf]
  unfold UntiltPoint.seminorm
  rw [dif_pos f.2]
  simp only [Subtype.coe_eta, hηf]
  rw [hC'.2.2.2.2.2.1, hC'.1, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormLaurent.untiltNorm_eq_one_iff hN Q'.dist W).mpr (hGe ▸ hcG)]
  simp

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter
