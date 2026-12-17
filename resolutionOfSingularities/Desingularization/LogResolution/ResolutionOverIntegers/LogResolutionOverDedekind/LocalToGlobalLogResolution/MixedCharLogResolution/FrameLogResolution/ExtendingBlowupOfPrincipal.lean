import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LevelData
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] (m : ℕ)

theorem existsExtendingBlowup_of_existsPrincipalLogResolution (h1 : ExistsLevelLogBlowupData.{u} p m) (h2 : ExistsComponentIdealData.{u} p m) (h3 : ExistsComponentSncBlowupData.{u} p m) (h4 : ExistsQuotientLevelData.{u} p m)
    (h5 : ExistsExtendingBlowupOfQuotientLevelData.{u} p m) (hS : ExistsPrincipalLogResolutionExtendingFaithful.{u} p m) (hN : ExistsPrincipalLogResolutionExtendingCharZero.{u} p m) (hT : ExistsLogResolutionTrivialOverSncOpen.{u} p) (c : LevelExtensionData.{u} p m) :
    ExistsExtendingBlowup c := by
  obtain ⟨Vs0, Vs1, V0a, Ja, f1⟩ := h1 hS c
  obtain ⟨Wb, Vb, f3⟩ := h3 c Vs0 Vs1 V0a Ja f1 (h2 hN hT c Vs0 Vs1 V0a Ja f1)
  obtain ⟨a', b', W'', V'', s, f4⟩ := h4 c Vs0 Vs1 V0a Ja f1 Wb Vb f3
  exact h5 hS c Vs0 Vs1 V0a Ja f1 Wb Vb f3 a' b' W'' V'' s f4

theorem existsPrincipalLogResolutionExtendingFaithful_succ (hR : PrincipalLogResolutionReducesToPrincipalIdeals.{u} p (m + 1)) (hC : SaturationOfExistsExtendingBlowup.{u} p m) (h1 : ExistsLevelLogBlowupData.{u} p m)
    (h2 : ExistsComponentIdealData.{u} p m) (h3 : ExistsComponentSncBlowupData.{u} p m) (h4 : ExistsQuotientLevelData.{u} p m) (h5 : ExistsExtendingBlowupOfQuotientLevelData.{u} p m) :
    ExistsPrincipalLogResolutionExtendingFaithful.{u} p m → ExistsPrincipalLogResolutionExtendingCharZero.{u} p m → ExistsLogResolutionTrivialOverSncOpen.{u} p → ExistsPrincipalLogResolutionExtendingFaithful.{u} p (m + 1) :=
  fun hS hN hT => hR (hC (existsExtendingBlowup_of_existsPrincipalLogResolution p m h1 h2 h3 h4 h5 hS hN hT))

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties
