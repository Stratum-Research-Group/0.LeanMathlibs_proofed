import Desingularization.SemistableReduction.PolydiscInvariance.BlowupDomination
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.GaussPointHypotheses
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.PrincipalIntegralClosure
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.RhoCriteria
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K]

end

variable [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.space_and_blowup_properties (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {s : Desingularization.LogRegularModels.IdealSheaf k A.K} (hs : A.IsStable s) :
    Desingularization.LogRegularModels.IsNormalVariety A.space ∧ A.F.IsNormalizedBlowupModel A.space ∧ Desingularization.LogRegularModels.IsOpenSubspace A.space A.space ∧ A.F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup A.space s) ∧ Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup A.space s) ∧
    A.F.G.IsCoveredByInvariantCharts (Desingularization.LogRegularModels.normalizedBlowup A.space s) ∧ IsProperBirational (Desingularization.LogRegularModels.normalizedBlowup A.space s) A.space ∧ A.F.IsAdmissibleIdeal (Desingularization.LogRegularModels.normalizedBlowup A.space s) A.uniformizerIdeal ∧
    A.F.tube (Desingularization.LogRegularModels.normalizedBlowup A.space s) = A.F.tube A.space ∧ Desingularization.LogRegularModels.IsOpenSubspace (Desingularization.LogRegularModels.normalizedBlowup A.space s) (Desingularization.LogRegularModels.normalizedBlowup A.space s) ∧
    ∀ R, (R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s ∧ (1 : A.K) ∈ A.uniformizerIdeal R) ↔ (R ∈ A.space ∧ (1 : A.K) ∈ A.F.π R) := by
  have hX : Desingularization.LogRegularModels.IsNormalVariety A.space := A.F.var
  have hMX : A.F.IsNormalizedBlowupModel A.space := (hL.model.self A.F).1
  have hMs : A.F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup A.space s) := hL.model.isModel_blowup hMX hs.1
  obtain ⟨hVs, hIs, hMod, hQπ, htube, hone⟩ := hL.model.var hMs
  exact ⟨hX, hMX, isOpenSubspace_self hL.var hX, hMs, hVs, hIs, hMod, hQπ, htube, isOpenSubspace_self hL.var hVs, hone⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.exists_chain_on_blowup_sameAt (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hF : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {s : Desingularization.LogRegularModels.IdealSheaf k A.K} (hs : A.IsStable s) :
    ∃ c' : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain A.F (Desingularization.LogRegularModels.normalizedBlowup A.space s), c'.tor = A.c.tor ∧ _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.SamePresentations A.c c' ∧ _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsEquivariant A.c (Desingularization.LogRegularModels.normalizedBlowup A.space s) ∧
      _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsEquivariant c' (Desingularization.LogRegularModels.normalizedBlowup A.space s) := by
  obtain ⟨hX, hMX, hoX, hMs, hVs, hIs, -, -, -, hos, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.space_and_blowup_properties hL A hs
  obtain ⟨-, c', htor, hsame⟩ := hF.chainLifts A.c hMX hoX A.F.inv s (Desingularization.LogRegularModels.normalizedBlowup A.space s) hs hos
  have hInv : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStable A.c A.space s := ⟨hs.1.1, hs.1.2.1, hs.2⟩
  exact ⟨c', htor, hsame, (hF.chainProperties.eqv_of_inv_blowup A.c hX A.F.inv hInv).2,
    (hF.chainProperties.eqv_of_inv_blowup c' hVs hIs (hF.chainProperties.pi c' hMs hos hIs).1).1⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.exists_wordAt (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hF : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {s : Desingularization.LogRegularModels.IdealSheaf k A.K} (hs : A.IsStable s)
    {R : Subalgebra k A.K} (hR : R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s) :
    ∃ l, A.c.IsPresentationWordAt R l ∧ (∀ p ∈ l, PreservesCoeffs p.τ R) ∧ PreservesCoeffs (composeList l).τ R ∧
      (∀ p ∈ l, ∀ f ∈ A.uniformizerIdeal R, HasCoeffsIn (Desingularization.LogRegularModels.radical R (A.uniformizerIdeal R)) (p.τ f)) ∧ (∀ p ∈ l, ∀ m ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal R, MapsToUnitMultiple R p.τ m) ∧
      (∀ J, A.IsStable J → ∀ p ∈ l, PreservesCoeffs p.τ (Desingularization.LogRegularModels.integralClosureIdeal R (Desingularization.LogRegularModels.pullback A.space J R))) := by
  obtain ⟨hX, hMX, hoX, hMs, hVs, hIs, hMod, -, -, hos, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.space_and_blowup_properties hL A hs
  obtain ⟨c', htor, hsame, hEqc, hEqc'⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.exists_chain_on_blowup_sameAt hL hF A hs
  obtain ⟨l, hl⟩ := hF.chainProperties.word_ex c' hVs hR
  have hok := hF.chainProperties.word_ok c' hR hl
  have hkp : ∀ p ∈ l, PreservesCoeffs p.τ R := fun p hp => (hF.chainProperties.mapsCoeffsInto_of_isMember c' hVs hIs hR (hok.1 p hp)).1
  have hπc := (hF.chainProperties.pi c' hMs hos hIs).2 R hR
  refine ⟨l, _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.wordAt_of_sameAt hsame htor hR hl, hkp, hF.seriesExpansion_exists.word_keeps l R.zero_mem hkp,
    fun p hp => (hπc p (hok.1 p hp)).1, fun p hp => (hπc p (hok.1 p hp)).2, fun J hJ p hp => ?_⟩
  have hInvJ : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStable A.c A.space J := ⟨hJ.1.1, hJ.1.2.1, hJ.2⟩
  have hInvP : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStable A.c (Desingularization.LogRegularModels.normalizedBlowup A.space s) (Desingularization.LogRegularModels.pullback A.space J) := (hF.stability.pullI A.c hX A.F.inv hVs hIs hMod.1 hEqc).1 hInvJ
  have hSI : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStrictlyStable c' (Desingularization.LogRegularModels.normalizedBlowup A.space s) (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal (Desingularization.LogRegularModels.pullback A.space J)) :=
    (hF.stability.icl_rad c' hVs hIs hEqc' (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.inv_of_sameAt hsame hInvP)).1
  exact hSI.2 R hR p (hok.1 p hp)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.descend_of_isGauss (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hF : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {s : Desingularization.LogRegularModels.IdealSheaf k A.K} (hs : A.IsStable s) {z ζ : A.Point}
    (hz : z ∈ A.F.tube A.space) (hg : A.c.IsGaussPoint z ζ) {z₀ ξ : Subalgebra k A.K} (hz₀ : IsCenterOnNormalizedBlowup A.F s z z₀)
    (hξ : IsCenterOnNormalizedBlowup A.F s ζ ξ) :
    (Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal ξ → Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal z₀) ∧ (∀ m ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal ξ, ∃ m' ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal z₀, Desingularization.LogRegularModels.IsUnitIn ξ (m / m')) ∧
    (∀ J, A.IsStable J → IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space J) ξ → IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space J) z₀) ∧ ξ ∈ Desingularization.LogRegularModels.spec z₀ := by
  obtain ⟨hX, hMX, hoX, hMs, hVs, hIs, hMod, -, htube, hos, hone⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.space_and_blowup_properties hL A hs
  obtain ⟨c', htor, hsame, hEqc, hEqc'⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.exists_chain_on_blowup_sameAt hL hF A hs
  have hz' : z ∈ A.F.tube (Desingularization.LogRegularModels.normalizedBlowup A.space s) := by rw [htube]; exact hz
  have hg' : c'.IsGaussPoint z ζ := (hF.gaussPointProperties.same A.c c' hMX hoX A.F.inv hVs hMod.1 hEqc rfl hsame
    (fun R hR h1 => ((hone R).1 ⟨hR, h1⟩).1) z hz' ζ).2 hg
  have hGaussPoint := hF.gaussPointProperties.gaussPointOfNormalizedBlowup c' hMs hos hIs z hz' ζ hg' z₀ hz₀.1 ξ hξ.1 hz₀.2 hξ.2
  refine ⟨hGaussPoint.2.1, hGaussPoint.2.2.2.1, fun J hJ hP => ?_, hGaussPoint.1⟩
  have hInvJ : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStable A.c A.space J := ⟨hJ.1.1, hJ.1.2.1, hJ.2⟩
  have hInvP : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStable A.c (Desingularization.LogRegularModels.normalizedBlowup A.space s) (Desingularization.LogRegularModels.pullback A.space J) := (hF.stability.pullI A.c hX A.F.inv hVs hIs hMod.1 hEqc).1 hInvJ
  have hSI : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStrictlyStable c' (Desingularization.LogRegularModels.normalizedBlowup A.space s) (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal (Desingularization.LogRegularModels.pullback A.space J)) :=
    (hF.stability.icl_rad c' hVs hIs hEqc' (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.inv_of_sameAt hsame hInvP)).1
  obtain ⟨g, hgξ⟩ := hP
  have hNξ : IsNormal ξ := (hL.base.pt (isPoint_of_mem hL.var hVs hξ.1)).2.1
  have hPξ : IsPrincipalAt (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal (Desingularization.LogRegularModels.pullback A.space J)) ξ := ⟨g, integralClosure_spanIn_singleton_eq hL.icl hNξ hgξ⟩
  obtain ⟨g', hg'⟩ := hGaussPoint.2.2.2.2.2.1 _ hSI hPξ
  have hNz : IsNormal z₀ := (hL.base.pt (isPoint_of_mem hL.var hVs hz₀.1)).2.1
  obtain ⟨hIdealSubset, hIs', -⟩ := hL.idls.at_pt hos hInvP.1 hz₀.1
  exact ⟨g', eq_spanIn_singleton_of_integralClosure_eq hL.icl hNz hIdealSubset hIs' hg'⟩

end Desingularization.SemistableReduction.CubeTranslations.RhoCriteria
