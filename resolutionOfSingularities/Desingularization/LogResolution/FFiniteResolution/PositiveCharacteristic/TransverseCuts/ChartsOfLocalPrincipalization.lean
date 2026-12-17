import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.IrrationalLinearIndependence
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.OrderCalculus
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.PrincipalPullbackOnNormalizedBlowup
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ChartsOfCubeWithIrrationalRatio
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SimpleNormalCrossingsCharts
universe u

theorem chartsOfLocalPrincipalizationOrCube_of_chartsOfCube {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
    (hSA : BallAppending.StrictDecreaseOfSmallerCodim k) (hCalc : BallAppending.OrderCalculus k) (hGC : GaussPointMemClass k) (hLI : LogRegularAndSncLociAreOpen k) (hModelIsBlowupOfFrame : ModelIsBlowupOfFrame k)
    (hMonomializationCalculus : MonomializationCalculus k) (hLK : LocalizationPreservesProperties k) (hSO : StableUnderIdealOps k) (hLE : BallAppending.ExistsLocalization k)
    (hV : BirationalSubalgebras.VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hN2 : NormalizedBlowupUniversalProperties k) (hP : ValuativePointProperties k) (hM : ModelProperties k) (hCC : ChartsOfCubeWithIrrationalRatio k) :
    ChartsOfLocalPrincipalizationOrCube k := by
  rintro n hL A m hn hA hcod hsm w hw ⟨a, b, ha, hb, hirr⟩ J₁ hJ₁
  obtain ⟨η, hg, hηc, _, _, -⟩ := hGC A w hw
  obtain ⟨hne, hfb⟩ := hA w hw.1 η hg
  have hab : A.IsStable (mulIdeal a b) := ((hSO A.K A.j A.F A.c).2 a b ha hb).2.1
  have hJ : A.IsStable (mulIdeal J₁ (mulIdeal a b)) := ((hSO A.K A.j A.F A.c).2 J₁ _ hJ₁ hab).2.1
  rcases hL A hn w hw η hg hne hfb _ hJ with ⟨I, hIs, ξ, hξ, hηξ, hgood, hprξ⟩ | hcube
  swap
  · exact hCC A m hcod hsm w hw J₁ a b hJ₁ ha hb hirr hcube
  obtain ⟨J, hJe⟩ : ∃ J, J = mulIdeal J₁ (mulIdeal a b) := ⟨_, rfl⟩
  rw [← hJe] at hJ hprξ
  have h3 : A.IsStable (mulIdeal I J) := ((hSO A.K A.j A.F A.c).2 I J hIs hJ).2.1
  have hv3 := isNormalSeparatedVariety_normalizedBlowup hN A h3
  obtain ⟨F', c', hX', hloc, pp⟩ := hLE A (mulIdeal I J) (normalizedBlowup A.space (mulIdeal I J)) h3 (isOpenIn_self hV hv3)
    ⟨⊤, hV.top hv3⟩ ((hN.var A.F.var h3.1.1).2.2.2 A.F.G A.F.inv h3.1.2.1)
  have hk := hLK A (mulIdeal I J) F' c' pp hloc
  obtain ⟨φ, hφ, hφi⟩ := (hLI (withFrame A F' c' pp)).1
  obtain ⟨_, hcl⟩ := hModelIsBlowupOfFrame A (mulIdeal I J) F' c' hloc hX' φ hφ
  have hξ3 : ξ ∈ F'.X := hX' ▸ SimpleNormalCrossingsCharts.mem_normalizedBlowup_mulIdeal_of_isPrincipalAt hV hI hN hN2 A hIs hJ hξ hprξ
  have hηL : η ∈ A.F.normalizedTube := hηc.1
  have hvF := F'.var
  have hφI : IsCoherentIdeal F'.X φ := hφ.1.1
  have hη1 : idealNorm F'.X φ η = 1 := by
    have hno := hP.norm_ops hvF hφI hφI ⟨ξ, hξ3, hηξ⟩
    refine (hno.2.2.2.2.2.2 ξ hξ3 hηξ).2 ((hφi ξ hξ3).2 ?_)
    unfold IsLogRegular
    rw [hk.2.2.2.1 ξ hξ3]
    exact hgood
  have hmod : A.F.IsNormalizedBlowup (normalizedBlowup A.space (mulIdeal I J)) := ⟨mulIdeal I J, h3.1, rfl⟩
  have hcen : ∀ z ∈ A.levelSet w, ∃ R', IsCenterOnBlowup A.F (mulIdeal I J) z R' ∧ IsLogRegular A.boundaryIdeal R' := by
    intro z hz
    have hzL : z ∈ A.F.normalizedTube := hz.1
    have hzη : z ∈ A.levelSet η := ⟨hzL, fun J' hJ' => (hz.2 J' hJ').trans (hηc.2 J' hJ').symm⟩
    obtain ⟨R', ⟨hR', hcR'⟩, _⟩ := hM.centre hmod hzL.1
    have hR'3 : R' ∈ F'.X := hX' ▸ hR'
    have hz1 : idealNorm F'.X φ z = 1 := (hcl η hηL z hzη).trans hη1
    have hno := hP.norm_ops hvF hφI hφI ⟨R', hR'3, hcR'⟩
    have hgd : IsLogRegular F'.π R' := (hφi R' hR'3).1 ((hno.2.2.2.2.2.2 R' hR'3 hcR').1 hz1)
    refine ⟨R', ⟨hR', hcR'⟩, ?_⟩
    unfold IsLogRegular at hgd ⊢
    rw [← hk.2.2.2.1 R' hR'3]
    exact hgd
  have hsee : ∀ z ∈ A.levelSet w, A.IsDominatedAt (mulIdeal I J) J z := by
    intro z hz
    obtain ⟨R', hCn, hgd⟩ := hcen z hz
    exact (hMonomializationCalculus A z hz.1 (mulIdeal I J) (mulIdeal I J) J h3 h3 hJ).2.2.2.1 R' hCn hgd
      (SimpleNormalCrossingsCharts.isPrincipalAt_pullback_of_mem_normalizedBlowup_mulIdeal hV hI hN hN2 A hIs hJ hCn.1 (hP.cen_loc hCn.2))
  have hπs : A.IsStable A.F.π := (hSO A.K A.j A.F A.c).1
  have hseeπ : ∀ z ∈ A.levelSet w, A.IsDominatedAt (mulIdeal I J) A.F.π z := by
    intro z hz
    obtain ⟨R', hCn, hgd⟩ := hcen z hz
    exact (hMonomializationCalculus A z hz.1 (mulIdeal I J) (mulIdeal I J) A.F.π h3 h3 hπs).2.2.2.1 R' hCn hgd
      (SimpleNormalCrossingsCharts.isPrincipalAt_pullback_of_mem_normalizedBlowup hI hN A h3 A.pp hCn.1 (hP.cen_loc hCn.2))
  have hlg : ∀ z ∈ A.F.normalizedTube, A.logIdealNorm A.F.π z = -1 := by
    intro z hz
    show Real.log (idealNorm A.F.X A.F.π z) = -1
    rw [hz.2, Real.log_exp]
  have hsee3 : ∀ z ∈ A.levelSet w, A.IsDominatedAt (mulIdeal I J) J₁ z ∧ A.IsDominatedAt (mulIdeal I J) a z ∧ A.IsDominatedAt (mulIdeal I J) b z := by
    intro z hz
    have h := hsee z hz
    generalize mulIdeal I J = Z at h h3 ⊢
    rw [hJe] at h
    have h1 := (hCalc.see.ops A Z _ _ h3.1 hJ₁.1 hab.1 z hz.1.1).1.1 h
    exact ⟨h1.1, (hCalc.see.ops A Z _ _ h3.1 ha.1 hb.1 z hz.1.1).1.1 h1.2⟩
  obtain ⟨a', ha', hi', hs'⟩ : ∃ a', A.IsStable a' ∧ Irrational (A.logIdealNorm a' w) ∧ ∀ z ∈ A.levelSet w, A.IsDominatedAt (mulIdeal I J) a' z := by
    rcases irrational_or_of_irrational_sub hirr with h | h
    exacts [⟨a, ha, h, fun z hz => (hsee3 z hz).2.1⟩, ⟨b, hb, h, fun z hz => (hsee3 z hz).2.2⟩]
  obtain ⟨Z', hZ', hnear, _⟩ := hSA A m 0 hcod hsm (mulIdeal I J) J₁ (A.levelSet w) h3 hJ₁ (fun z hz => hz.1)
    (fun z hz => (hsee3 z hz).1) (fun z hz => ⟨![A.F.π, a'], fun l => by
      fin_cases l
      exacts [⟨hπs, hseeπ z hz⟩, ⟨ha', hs' z hz⟩], by
      have e : (fun l => A.logIdealNorm (![A.F.π, a'] l) z) = ![(-1 : ℝ), A.logIdealNorm a' w] := by
        funext l; fin_cases l
        · exact hlg z hz.1
        · exact congrArg Real.log (hz.2 a' ha')
      exact e ▸ linearIndependent_neg_one_of_irrational hi'⟩)
  exact ⟨Z', hZ', hnear⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
