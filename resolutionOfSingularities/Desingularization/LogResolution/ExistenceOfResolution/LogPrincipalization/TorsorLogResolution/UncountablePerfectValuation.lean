import Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.ValuationTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorusFrameDescentConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorusFrameDescentConditionsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.FieldsOfGivenCharacteristic
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UncountablePerfectValuation
section
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.existsUncountablePerfectValuation (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.ExistsUncountablePerfectValuation.{u} p := by
  obtain ⟨O₀, i1, i2, i3, V₀, hAC, hF1, hcard⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.existsAlgClosedPerfectUncountable p
  let e : ULift.{u} O₀ ≃+* O₀ := ULift.ringEquiv
  have hch : CharP (ULift.{u} O₀) p := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.charP_transfer e
  have hpf : PerfectRing (ULift.{u} O₀) p := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.perfectRing_transfer e
  exact ⟨ULift.{u} O₀, inferInstance, hch, hpf, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.transferValuation e V₀,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.algClosed_transferValuation e V₀ hAC, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.semiF1_transferValuation e V₀ hF1, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.aleph0_lt_card_residueClasses_transferValuation e V₀ hcard⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UncountablePerfectValuation
