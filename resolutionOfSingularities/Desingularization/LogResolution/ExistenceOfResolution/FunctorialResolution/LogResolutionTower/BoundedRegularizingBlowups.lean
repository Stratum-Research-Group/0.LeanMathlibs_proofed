import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistenceOfLogResolutionTower
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetConstructions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RegularizingBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.BoundedRegularizingBlowups
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.bounded_regularizing_blowup_of_window_rules (p : ℕ) [Fact p.Prime] (hEx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistsAdmissibleConstantsViaJets.{u} p) (hPull : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.AdmissibleConstantsPullbackViaJets.{u} p)
    (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistsEquivariantRegularizingBlowupCenterViaJets.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.BoundedRegularizingBlowupOfWindowRules.{u} p := by
  intro hR eps
  choose Tr hTr using hR
  have hOK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr := hTr
  obtain ⟨Jd, hJ1, hJ2⟩ := hD Tr hOK
  refine ⟨ULift.{u} _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants, fun κ E => eps ≤ κ.down.eps ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsAdmissibleConstantsWithRoomViaJets Tr κ.down E, fun κ E => Jd κ.down E, ?_, ?_, ?_⟩
  · intro E hF hq
    obtain ⟨κ, h1, h2⟩ := hEx Tr hOK eps E hF hq
    exact ⟨⟨κ⟩, h1, h2⟩
  · intro κ E hF hA
    exact hJ1 κ.down E hF hA.2.1
  · intro κ E E' f hF hF' hm hs hn hq hA
    obtain ⟨n, hn, hsm⟩ := hn
    have hA' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsAdmissibleConstantsViaJets Tr κ.down E' := hPull Tr hOK κ.down E E' f hm ⟨n, hn.trans hA.1, hsm⟩ hq hA.2
    exact ⟨hJ2 κ.down E E' f hF hF' hm hs hA.2.1 hA', hJ1 κ.down E' hF' hA'⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.bounded_regularizing_blowup_of_principalization (hAE : ∀ (p : ℕ) [Fact p.Prime], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.AdmissibleConstantsExist.{u} p) (hEx : ∀ (p : ℕ) [Fact p.Prime], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowIdealExists.{u} p)
    (hU : ∀ (p : ℕ) [Fact p.Prime], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowIdealUnique.{u} p) (hB : ∀ (p : ℕ) [Fact p.Prime], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowIdealBallStable.{u} p)
    (hCD : ∀ (p : ℕ) [Fact p.Prime], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBlowupIsColouredRegular.{u} p) (hP : ∀ (p : ℕ) [Fact p.Prime], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.BallStableComapOfWindowDataHom.{u} p)
    (hE : ∀ (p : ℕ) [Fact p.Prime], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowIdealBaseChange.{u} p) (hUpEx : ∀ (p : ℕ) [Fact p.Prime], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistsAdmissibleConstantsViaJets.{u} p)
    (hUpPull : ∀ (p : ℕ) [Fact p.Prime], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.AdmissibleConstantsPullbackViaJets.{u} p) (hD : ∀ (p : ℕ) [Fact p.Prime], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistsEquivariantRegularizingBlowupCenterViaJets.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.BoundedFunctorialRegularizingBlowupOfPrincipalization.{u} := by
  intro hF p _
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.bounded_regularizing_blowup_of_window_rules p (hUpEx p) (hUpPull p) (hD p) (fun s => ?_)
  obtain ⟨T, hT⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_functorialLogResolutionTower hF p s
  exact ⟨T, hT, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.hasWindowIdealProperties_of p T hT (hAE p) (hEx p) (hU p) (hB p) (hCD p) (hP p) (hE p)⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.BoundedRegularizingBlowups
