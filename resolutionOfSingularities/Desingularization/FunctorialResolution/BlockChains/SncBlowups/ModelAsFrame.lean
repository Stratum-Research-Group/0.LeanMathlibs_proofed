import Desingularization.SemistableReduction.SncBlowups.ModelAsFrame
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.GaussPointPrincipalizationDefs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.SingularLocusIdeals.LocalizationPreserves
universe u

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.modelAsFrame {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (hV : NormalVarietyProperties k) (hM : NormalizedBlowupModelProperties k)
    (hLF : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizationProperties k) : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ModelAsFrame k := by
  intro A J F' c' hL hX' I' hI'
  obtain ⟨htube1, -, -, -, -, -, hlast⟩ := hLF A J F' c' hL
  obtain ⟨I, d, hIst, hI⟩ := hlast I' hI'
  have hmodJ : A.F.IsNormalizedBlowupModel F'.X := ⟨J, hL.st.1, hX'⟩
  have hT' : F'.tube F'.X = A.F.tube A.space := by
    rw [htube1]; exact (hM.var hmodJ).2.2.2.2.1
  refine ⟨⟨I, hIst, Set.ext fun R => ⟨fun hR => ?_, fun hR => ?_⟩⟩, fun w hw w' hw' => ?_⟩
  · obtain ⟨w, hw, -, hc⟩ := (hM.surj (⟨I, hIst.1, rfl⟩ : A.F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup A.space I)) hR).1
    rw [← hT'] at hw
    exact ((hI w hw).2 R |>.2 ⟨hR, hc⟩).1
  · have hmod : F'.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup F'.X I') := hM.isModel_blowup (hM.self F').1 hI'.1
    obtain ⟨w, hw, -, hc⟩ := (hM.surj hmod hR).1
    exact ((hI w hw).2 R |>.1 ⟨hR, hc⟩).1
  · have hwt : w ∈ A.F.tube A.space := hw.1
    have hwt' : w' ∈ A.F.tube A.space := hw'.1.1
    have hpos : 0 < A.idealNorm J w :=
      hM.pos (hM.self A.F).1 (isOpenSubspace_self hV A.F.var) hL.st.1.1 hL.st.1.2.2 hwt
    have e1 := (hI w (hT' ▸ hwt)).1
    have e2 := (hI w' (hT' ▸ hwt')).1
    rw [hw'.2 I hIst, hw'.2 J hL.st, e1] at e2
    exact (mul_left_cancel₀ (pow_ne_zero d hpos.ne') e2).symm

end Desingularization.SemistableReduction.SingularLocusIdeals
