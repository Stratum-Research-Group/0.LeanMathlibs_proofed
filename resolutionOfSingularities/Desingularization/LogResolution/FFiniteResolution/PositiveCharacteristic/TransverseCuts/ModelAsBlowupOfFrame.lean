import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.DominationOfLocalSubalgebras
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LocalizationPreservesProperties
universe u

theorem modelIsBlowupOfFrame_of_localizationProperties {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hV : VarietyProperties k) (hM : ModelProperties k)
    (hLF : BallAppending.LocalizationProperties k) : ModelIsBlowupOfFrame k := by
  intro A J F' c' hL hX' I' hI'
  obtain ⟨htube1, -, -, -, -, -, hlast⟩ := hLF A J F' c' hL
  obtain ⟨I, d, hIst, hI⟩ := hlast I' hI'
  have hmodJ : A.F.IsNormalizedBlowup F'.X := ⟨J, hL.st.1, hX'⟩
  have hT' : F'.tube F'.X = A.F.tube A.space := by
    rw [htube1]
    exact (hM.var hmodJ).2.2.2.2.1
  refine ⟨⟨I, hIst, Set.ext fun R => ⟨fun hR => ?_, fun hR => ?_⟩⟩, fun w hw w' hw' => ?_⟩
  · have hmodI : A.F.IsNormalizedBlowup (normalizedBlowup A.space I) := ⟨I, hIst.1, rfl⟩
    obtain ⟨w, hw, -, hc⟩ := (hM.surj hmodI hR).1
    rw [← hT'] at hw
    exact ((hI w hw).2 R |>.2 ⟨hR, hc⟩).1
  · have hmod : F'.IsNormalizedBlowup (normalizedBlowup F'.X I') := hM.isModel_normalizedBlowup (hM.self F').1 hI'.1
    obtain ⟨w, hw, -, hc⟩ := (hM.surj hmod hR).1
    exact ((hI w hw).2 R |>.1 ⟨hR, hc⟩).1
  · have hwt : w ∈ A.F.tube A.space := hw.1
    have hwt' : w' ∈ A.F.tube A.space := hw'.1.1
    have hpos : 0 < A.idealNorm J w :=
      hM.pos (hM.self A.F).1 (isOpenIn_self hV A.F.var) hL.st.1.1 hL.st.1.2.2 hwt
    have e1 := (hI w (hT' ▸ hwt)).1
    have e2 := (hI w' (hT' ▸ hwt')).1
    rw [hw'.2 I hIst, hw'.2 J hL.st, e1] at e2
    exact (mul_left_cancel₀ (pow_ne_zero d hpos.ne') e2).symm

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
