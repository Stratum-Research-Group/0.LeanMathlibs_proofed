import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LabelledSncOfSncWithDivisors
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.MonomialExponentBound
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LabelledSncCoordinates

def HasTraceGeometryAtBlowupPoints (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (h : ComponentSetting p K)
    [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] (j0 MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) (JJ : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K),
    BlowupHypotheses h j0 MM JJ → (∀ i j : Fin h.m, i ≠ j → Disjoint (h.D i.succ) (h.D j.succ)) →
    ∀ (c : ChartDatum p K h.m) (hc : IsAdaptedChartDatum h MM c), ∀ T ∈ normalizedBlowup h.FH.X j0,
      (1 : h.KH) ∉ pullback h.FH.X h.FH.π T → c.fractionChart ≤ h.O → IsLocalizationOf (residueSubalgebra h.O h.ρ c.fractionChart) T →
      ∀ [IsLocalRing T] (gT πT : T) (fT : Fin h.m → T),
      (gT : h.KH) = h.ρ ⟨c.g, hc.leO hc.unitGenerator_mem_chartRing⟩ → (πT : h.KH) = h.ρ ⟨c.π₀, hc.leO hc.πA⟩ →
      (∀ i, (fT i : h.KH) = h.ρ ⟨c.fs i, hc.leO (hc.fsA i)⟩) →
      pullback h.FH.X h.FH.π T = spanIn T {h.ρ ⟨c.π₀, hc.leO hc.πA⟩} → πT ≠ 0 → (∀ i, fT i ≠ 0) →
      HasTraceGeometry T (traceDivisors h.F h.D h.O h.ρ) πT fT

theorem existsLabelledSncCoordinates_of_hasTraceGeometryAtBlowupPoints (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] (H : HasTraceGeometryAtBlowupPoints.{u} p) : ExistsLabelledSncCoordinates.{u} p := by
  intro K _ _ _ h _ j0 MM JJ hy hdis c hc T hT hZ hR1O hLoc _ gT πT fT hg hπ hf hpull hπ0 hf0
  have hG := H K h j0 MM JJ hy hdis c hc T hT hZ hR1O hLoc gT πT fT hg hπ hf hpull hπ0 hf0
  have hW' : IsNormalVariety (normalizedBlowup h.FH.X j0) := ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.normalizedBlowupProperties p).var h.FH.var hy.q.1).1
  have hIsPt : IsChartPoint T := by
    obtain ⟨A, hA, hTA, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.varietyProperties p).pt hW' hT
    exact ⟨A, hA, hTA⟩
  have : IsNoetherianRing (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.isNoetherianRing p
  have : IsNoetherianRing T := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.MonomialPowerIdeal.isNoetherianRing_of_isChartPoint hIsPt
  have hπI : pullback h.FH.X h.FH.π T = spanIn T {(πT : h.KH)} := by
    rw [hπ]
    exact hpull
  refine exists_isLabelledSncCoordinates_of_isSncWithDivisors T (pullback h.FH.X h.FH.π) (traceDivisors h.F h.D h.O h.ρ) ?_ πT fT (hy.sncH T hT hZ) hπI hπ0 hf0 hG
  intro i S hS
  obtain ⟨R, -, -, -, -, -, hd⟩ := hS
  exact hd

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
