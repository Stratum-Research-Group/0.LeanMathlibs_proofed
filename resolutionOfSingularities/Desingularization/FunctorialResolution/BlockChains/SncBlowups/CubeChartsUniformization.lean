import Desingularization.SemistableReduction.SncBlowups.CubeChartsUniformization
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.ChartsOfGaussPointPrincipalization
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.CubeSystemModels
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.SingularLocusIdeals.NormalCrossingsModels
universe u

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.allChartsOfCubeLocalUniformization_of_existsModelNearClassOfCube {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
    (hSA : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRefinementOfSmallerCodim k) (hCS : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ChartsOfGaussPointSupport k) (hGC : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.GaussPointMemClass k) (hLI : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.GoodSncLociStableIdeals k) (hModelAsFrame : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ModelAsFrame k)
    (hPrincipalizationCalculus : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.PrincipalizationCalculus k) (hLK : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.LocalizationPreserves k) (hSO : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.IsStableUnderIdealOps k) (hLE : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLocalization k)
    (hV : BirationalAlgebra.NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) (hN2 : NormalizedBlowupProperties k) (hP : SeminormPointProperties k) (hM : NormalizedBlowupModelProperties k) (hCC : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsModelNearClassOfCube k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.AllChartsOfCubeLocalUniformization k := by
  intro n hL A m hn hcod hsm w hw J hJ
  obtain ⟨η, hg, hηc, _, _, hηs⟩ := hGC A w hw
  by_cases hne : η.R = ⊤
  swap
  · exact hCS A m hcod hsm w hw η hηc hne hηs J hJ
  rcases hL A hn w hw η hg hne J hJ with ⟨I, hIs, ξ, hξ, hηξ, hgood, hprξ⟩ | hcube
  swap
  · exact hCC A m hcod hsm w hw J hJ hcube
  have h3 : A.IsStable (mulIdeal I J) := ((hSO A.K A.j A.F A.c).2 I J hIs hJ).2.1
  have hv3 := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.NormalCrossingsModels.isNormalVariety_normalizedBlowup hN A h3
  obtain ⟨F', c', hX', hloc, pp⟩ := hLE A (mulIdeal I J) (Desingularization.LogRegularModels.normalizedBlowup A.space (mulIdeal I J)) h3 (isOpenSubspace_self hV hv3)
    ⟨⊤, hV.top hv3⟩ ((hN.var A.F.var h3.1.1).2.2.2 A.F.G A.F.inv h3.1.2.1)
  have hk := hLK A (mulIdeal I J) F' c' pp hloc
  obtain ⟨φ, hφ, hφi⟩ := (hLI (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F' c' pp)).1
  obtain ⟨_, hcl⟩ := hModelAsFrame A (mulIdeal I J) F' c' hloc hX' φ hφ
  have hξ3 : ξ ∈ F'.X := hX' ▸ _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.NormalCrossingsModels.mem_normalizedBlowup_mulIdeal_of_isPrincipalAt hV hI hN hN2 A hIs hJ hξ hprξ
  have hηL : η ∈ A.F.link := hηc.1
  have hvF := F'.var
  have hφI : Desingularization.LogRegularModels.IsCoherentIdeal F'.X φ := hφ.1.1
  have hη1 : Desingularization.LogRegularModels.idealNorm F'.X φ η = 1 := by
    have hno := hP.norm_ops hvF hφI hφI ⟨ξ, hξ3, hηξ⟩
    refine (hno.2.2.2.2.2.2 ξ hξ3 hηξ).2 ((hφi ξ hξ3).2 ?_)
    unfold Desingularization.LogRegularModels.IsLogRegular
    rw [hk.2.2.2.1 ξ hξ3]
    exact hgood
  have hmod : A.F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup A.space (mulIdeal I J)) := ⟨mulIdeal I J, h3.1, rfl⟩
  have hcen : ∀ z ∈ A.levelSet w, ∃ R', IsCenterOnNormalizedBlowup A.F (mulIdeal I J) z R' ∧ Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal R' := by
    intro z hz
    have hzL : z ∈ A.F.link := hz.1
    have hzη : z ∈ A.levelSet η := ⟨hzL, fun J' hJ' => (hz.2 J' hJ').trans (hηc.2 J' hJ').symm⟩
    obtain ⟨R', ⟨hR', hcR'⟩, _⟩ := hM.centre hmod hzL.1
    have hR'3 : R' ∈ F'.X := hX' ▸ hR'
    have hz1 : Desingularization.LogRegularModels.idealNorm F'.X φ z = 1 := (hcl η hηL z hzη).trans hη1
    have hno := hP.norm_ops hvF hφI hφI ⟨R', hR'3, hcR'⟩
    have hgd : Desingularization.LogRegularModels.IsLogRegular F'.π R' := (hφi R' hR'3).1 ((hno.2.2.2.2.2.2 R' hR'3 hcR').1 hz1)
    refine ⟨R', ⟨hR', hcR'⟩, ?_⟩
    unfold Desingularization.LogRegularModels.IsLogRegular at hgd ⊢
    rw [← hk.2.2.2.1 R' hR'3]
    exact hgd
  have hsee : ∀ z ∈ A.levelSet w, A.ModelBoundsTaylorNorm (mulIdeal I J) J z := by
    intro z hz
    obtain ⟨R', hCn, hgd⟩ := hcen z hz
    exact (hPrincipalizationCalculus A z hz.1 (mulIdeal I J) (mulIdeal I J) J h3 h3 hJ).2.2.2.1 R' hCn hgd
      (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.NormalCrossingsModels.isPrincipalAt_pullback_of_mem_normalizedBlowup_mulIdeal hV hI hN hN2 A hIs hJ hCn.1 (hP.cen_loc hCn.2))
  have hπs : A.IsStable A.F.π := (hSO A.K A.j A.F A.c).1
  have hseeπ : ∀ z ∈ A.levelSet w, A.ModelBoundsTaylorNorm (mulIdeal I J) A.F.π z := by
    intro z hz
    obtain ⟨R', hCn, hgd⟩ := hcen z hz
    exact (hPrincipalizationCalculus A z hz.1 (mulIdeal I J) (mulIdeal I J) A.F.π h3 h3 hπs).2.2.2.1 R' hCn hgd
      (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.NormalCrossingsModels.isPrincipalAt_pullback_of_mem_normalizedBlowup hI hN A h3 A.pp hCn.1 (hP.cen_loc hCn.2))
  have hlg : ∀ z ∈ A.F.link, A.logNorm A.F.π z = -1 := by
    intro z hz
    show Real.log (Desingularization.LogRegularModels.idealNorm A.F.X A.F.π z) = -1
    rw [hz.2, Real.log_exp]
  obtain ⟨Z', hZ', hnear, _⟩ := hSA A m 0 hcod hsm (mulIdeal I J) J (A.levelSet w) h3 hJ (fun z hz => hz.1) hsee
    (fun z hz => ⟨fun _ => A.F.π, fun _ => ⟨hπs, hseeπ z hz⟩,
      NormalCrossingsModels.linearIndependent_const_fin_one (by rw [hlg z hz.1]; norm_num)⟩)
  exact ⟨Z', hZ', hnear⟩

end Desingularization.SemistableReduction.SingularLocusIdeals
