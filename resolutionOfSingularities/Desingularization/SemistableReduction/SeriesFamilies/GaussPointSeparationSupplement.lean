import Desingularization.SemistableReduction.SeriesFamilies.GaussCenter
import Desingularization.SemistableReduction.SeriesFamilies.IdealNormMaximality
import Desingularization.SemistableReduction.SeriesFamilies.GaussPointSeparation
import Desingularization.Statements

open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.GaussCenters
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} {F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : _root_.Desingularization.LogRegularModels.Model k K}

end

variable (k : Type u) [Field k]

theorem gaussPointSeparation_of_theories (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hA : CoeffSpanProperties k) (hG : GaussNormProperties k) (hC : PresentationChainWordProperties k) (hP : SeminormPointProperties k)
    (hM : NormalizedBlowupModelProperties k) (hId : CoherentIdealProperties k) (hIc : IntegralClosureProperties k) (hKp : CoeffPreservationProperties k) (hKr : KrullProperty k) (hS : StableIdealSheafProperties k)
    (hGD : GoodDescendsFromGenericTranslate k) (hL27 : BallPresentations.GaussPointUnique k) (hLOC : BallPresentations.IntegralClosureEqOfNormEq k) (hSep : TubePointsSeparatedByIdealNorms k) : BallPresentations.GaussPointSeparation k := by
  intro K _ _ j F W V c hW ho hI w hw η hg
  have hSB := _root_.Desingularization.SemistableReduction.BallFamilies.GaussCenters.stableIdealClosureProperties_of_theories k hB hV hA hG hC hP hM hId hIc hS hL27 hLOC K j F W V c hW ho hI
  refine ⟨fun w' hw' => ⟨fun hg' J hJ => ?_, fun H => ?_⟩, fun z hz ξ hξ hwz hηξ => ?_⟩
  · rw [(hSB.2.2.2 J hJ.1).mp hJ w' hw'.2 η hg', (hSB.2.2.2 J hJ.1).mp hJ w hw.2 η hg]
  · obtain ⟨⟨η', hη', -⟩, -⟩ := hL27 K j F W V c hW ho hI w' hw'.2
    have hηt := (hL27 K j F W V c hW ho hI w hw.2).2 η hg
    have hη't := (hL27 K j F W V c hW ho hI w' hw'.2).2 η' hη'
    have hlt : _root_.Desingularization.LogRegularModels.idealNorm F.X F.π η < 1 := by
      rw [hηt.2.1, hw.1.2]; have h := Real.exp_lt_exp.mpr (show (-1 : ℝ) < 0 by norm_num)
      simpa using h
    have e : η = η' := hSep hW ho hηt.1 hη't.1 hlt (fun J hJ hcos => by
      obtain ⟨Jst, hst, -, hn⟩ := hSB.2.2.1 J hJ hcos
      calc _root_.Desingularization.LogRegularModels.idealNorm V J η = _root_.Desingularization.LogRegularModels.idealNorm V Jst w := (hn w hw.2 η hg).symm
        _ = _root_.Desingularization.LogRegularModels.idealNorm V Jst w' := (H Jst hst).symm
        _ = _root_.Desingularization.LogRegularModels.idealNorm V J η' := hn w' hw'.2 η' hη')
    rw [e]
    exact hη'
  · have hVv : _root_.Desingularization.LogRegularModels.IsNormalVariety V := isNormalVariety_of_isOpenSubspace hV (hM.var hW).1 ho hz
    obtain ⟨h1, h2, h3, -⟩ := gaussCenter_mem_spec_and_descends hB hV hA hG hC hP hM hId hIc hKp hKr hS hGD c hW ho hI hg hz hξ hwz hηξ
    exact ⟨((hV.gen hVv hz).1 h1).2, h2, h3⟩

end Desingularization.SemistableReduction.BallFamilies.GaussCenters

