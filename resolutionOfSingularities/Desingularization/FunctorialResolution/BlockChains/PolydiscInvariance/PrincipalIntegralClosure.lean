import Desingularization.SemistableReduction.PolydiscInvariance.PrincipalIntegralClosure
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.UnitBallInvariance
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.RhoCriteria
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.inv_of_sameAt {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V V' : Desingularization.LogRegularModels.Model k K} {c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V} {c' : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V'}
    (hsame : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.SamePresentations c c') {J : Desingularization.LogRegularModels.IdealSheaf k K} (h : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStable c V' J) : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStable c' V' J := by
  refine ⟨h.1, h.2.1, fun m' hm' => ?_⟩
  obtain ⟨m, hm, hAt⟩ := exists_mem_of_forall₂_right hsame hm'
  intro R hR p hp f hf
  rw [hAt R hR] at hp
  exact h.2.2 m hm R hR p hp f hf

end

variable [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.see_of_isGauss (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hF : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (W J : Desingularization.LogRegularModels.IdealSheaf k A.K) (z ζ : A.Point)
    (hW : A.IsStable W) (hJ : A.IsStable J) (hz : z ∈ A.F.tube A.space) (hg : A.c.IsGaussPoint z ζ) (hGd : IsLogRegularAtCenterOnBlowup A.F W ζ)
    (hPr : IsPrincipalAtCenterOnBlowup A.F W J ζ) : A.ModelBoundsTaylorNorm W J z := by
  have hX : Desingularization.LogRegularModels.IsNormalVariety A.space := A.F.var
  have hMX : A.F.IsNormalizedBlowupModel A.space := (hL.model.self A.F).1
  have hoX : Desingularization.LogRegularModels.IsOpenSubspace A.space A.space := isOpenSubspace_self hL.var hX
  have hMs : A.F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup A.space W) := hL.model.isModel_blowup hMX hW.1
  obtain ⟨hVs, hIs, hMod, -, htube, hone⟩ := hL.model.var hMs
  have hos := isOpenSubspace_self hL.var hVs
  obtain ⟨-, c', htor, hsame⟩ := hF.chainLifts A.c hMX hoX A.F.inv W (Desingularization.LogRegularModels.normalizedBlowup A.space W) hW hos
  have hInvW : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStable A.c A.space W := ⟨hW.1.1, hW.1.2.1, hW.2⟩
  have hInvJ : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStable A.c A.space J := ⟨hJ.1.1, hJ.1.2.1, hJ.2⟩
  have hEqc : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsEquivariant A.c (Desingularization.LogRegularModels.normalizedBlowup A.space W) := (hF.chainProperties.eqv_of_inv_blowup A.c hX A.F.inv hInvW).2
  have hz' : z ∈ A.F.tube (Desingularization.LogRegularModels.normalizedBlowup A.space W) := by
    rw [htube]
    exact hz
  have hg' : c'.IsGaussPoint z ζ := (hF.gaussPointProperties.same A.c c' hMX hoX A.F.inv hVs hMod.1 hEqc rfl hsame
    (fun R hR h1 => ((hone R).1 ⟨hR, h1⟩).1) z hz' ζ).2 hg
  obtain ⟨z₀, ⟨hz₀, hzz₀⟩, -⟩ := hL.model.centre hMs hz
  obtain ⟨ξ, ⟨hξ, hζξ⟩, hξG⟩ := hGd
  have hGaussPoint := hF.gaussPointProperties.gaussPointOfNormalizedBlowup c' hMs hos hIs z hz' ζ hg' z₀ hz₀ ξ hξ hzz₀ hζξ
  have hgood : Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal z₀ := hGaussPoint.2.1 hξG
  obtain ⟨ξ', ⟨hξ', hζξ'⟩, hP⟩ := hPr
  have hξe : ξ' = ξ := hL.valuation_point.cen_uniq hVs hξ' hξ hζξ' hζξ
  rw [hξe] at hP
  have hEqc' : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsEquivariant c' (Desingularization.LogRegularModels.normalizedBlowup A.space W) := (hF.chainProperties.eqv_of_inv_blowup c' hVs hIs (hF.chainProperties.pi c' hMs hos hIs).1).1
  have hInvP : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStable A.c (Desingularization.LogRegularModels.normalizedBlowup A.space W) (Desingularization.LogRegularModels.pullback A.space J) :=
    (hF.stability.pullI A.c hX A.F.inv hVs hIs hMod.1 hEqc).1 hInvJ
  have hInvP' : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStable c' (Desingularization.LogRegularModels.normalizedBlowup A.space W) (Desingularization.LogRegularModels.pullback A.space J) := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.inv_of_sameAt hsame hInvP
  have hSI : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStrictlyStable c' (Desingularization.LogRegularModels.normalizedBlowup A.space W) (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal (Desingularization.LogRegularModels.pullback A.space J)) := (hF.stability.icl_rad c' hVs hIs hEqc' hInvP').1
  obtain ⟨g, hgξ⟩ := hP
  have hNξ : IsNormal ξ := (hL.base.pt (isPoint_of_mem hL.var hVs hξ)).2.1
  have hPξ : IsPrincipalAt (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal (Desingularization.LogRegularModels.pullback A.space J)) ξ := ⟨g, integralClosure_spanIn_singleton_eq hL.icl hNξ hgξ⟩
  obtain ⟨g', hg'⟩ := hGaussPoint.2.2.2.2.2.1 _ hSI hPξ
  have hNz : IsNormal z₀ := (hL.base.pt (isPoint_of_mem hL.var hVs hz₀)).2.1
  obtain ⟨hIdealSubset, hIs', -⟩ := hL.idls.at_pt hos hInvP.1 hz₀
  have hPz : IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space J) z₀ := ⟨g', eq_spanIn_singleton_of_integralClosure_eq hL.icl hNz hIdealSubset hIs' hg'⟩
  exact hC.cn.pr_see A.pp hW.1 hJ.1 hz ⟨z₀, ⟨hz₀, hzz₀⟩, hgood⟩ ⟨z₀, ⟨hz₀, hzz₀⟩, hPz⟩

end Desingularization.SemistableReduction.CubeTranslations.RhoCriteria
