import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.FlatOverBase
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncPrincipalizationOverPerfectFields
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistenceOfLogResolutionTower
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_functorialLogResolutionTower (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExistsFunctorialPrincipalizationWithNormalCrossings.{u}) (p : ℕ) [Fact p.Prime] (s : ℕ) :
    ∃ T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFunctorialLogResolutionTower (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) p s T :=
  h (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) p s

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.centerNormEqOfSamePullback_of_smoothPullback (p : ℕ) [Fact p.Prime] (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.CenterNormSmoothPullback.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.CenterNormEqOfSamePullback.{u} p := by
  intro s T hT V R a b ha hb hsa hsb B I hI hB hIab O _ _ _ Vp ρ i
  have hB' : (fun n => a ⁻¹' B n) = (fun n => b ⁻¹' B n) := funext hB
  have e1 := h s T hT V R a ha hsa B I hI O Vp ρ i
  have e2 := h s T hT V R b hb hsb B I hI O Vp ρ i
  rw [← e1, ← e2, hB', hIab]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.hasWindowIdealProperties_of (p : ℕ) [Fact p.Prime] {s : ℕ} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFunctorialLogResolutionTower (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) p s T)
    (hAE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.AdmissibleConstantsExist.{u} p) (hEx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowIdealExists.{u} p) (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowIdealUnique.{u} p) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowIdealBallStable.{u} p)
    (hCD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBlowupIsColouredRegular.{u} p) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.BallStableComapOfWindowDataHom.{u} p) (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowIdealBaseChange.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.HasWindowIdealProperties T := by
  refine ⟨fun X J hJ => hAE s T hT X J hJ, ?_, ?_, fun X X' f hf J hJ => hP s X X' f hf J hJ,
    fun Θ X X' f hf J hJ hA => hE s T hT Θ X X' f hf J hJ hA⟩
  · intro Θ X J hJ hA
    obtain ⟨K, hK⟩ := hEx s T hT Θ X J hJ hA
    exact ⟨K, hK, fun K' hK' => hU s T hT Θ X J K' K hJ hA hK' hK⟩
  · intro Θ X J K hJ hA hK
    exact ⟨hB s T hT Θ X J K hJ hA hK, hCD s T hT Θ X J K hJ hA hK⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistenceOfLogResolutionTower
