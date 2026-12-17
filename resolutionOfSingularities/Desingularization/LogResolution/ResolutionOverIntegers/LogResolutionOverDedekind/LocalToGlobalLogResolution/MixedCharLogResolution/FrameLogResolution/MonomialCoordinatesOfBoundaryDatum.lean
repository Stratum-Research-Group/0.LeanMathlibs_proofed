import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BoundaryCoordinateDatum
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BoundaryGeneratorPowers
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DisjointedDivisors Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UnitMultipleCoordinates

def ExistsBoundaryCoordinateDatum (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (h : ComponentSetting p K)
    [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] (j0 MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) (JJ : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K),
    BlowupHypotheses h j0 MM JJ → (∀ i j : Fin h.m, i ≠ j → Disjoint (h.D i.succ) (h.D j.succ)) →
    ∀ (c : ChartDatum p K h.m) (hc : IsAdaptedChartDatum h MM c), ∀ T ∈ normalizedBlowup h.FH.X j0,
      (1 : h.KH) ∉ pullback h.FH.X h.FH.π T → c.fractionChart ≤ h.O → IsLocalizationOf (residueSubalgebra h.O h.ρ c.fractionChart) T →
      ∀ [IsLocalRing T] (gT πT : T) (fT : Fin h.m → T),
      (gT : h.KH) = h.ρ ⟨c.g, hc.leO hc.unitGenerator_mem_chartRing⟩ → (πT : h.KH) = h.ρ ⟨c.π₀, hc.leO hc.πA⟩ →
      (∀ i, (fT i : h.KH) = h.ρ ⟨c.fs i, hc.leO (hc.fsA i)⟩) →
      pullback h.FH.X h.FH.π T = spanIn T {h.ρ ⟨c.π₀, hc.leO hc.πA⟩} →
      ∃ (r s : ℕ) (x : Fin r → T) (y : Fin h.m → T) (σ : Fin s ↪ Fin h.m), IsBoundaryCoordinateDatum T πT fT x y σ

theorem existsMonomialCoordinateDatum_of_existsBoundaryCoordinateDatum (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] (H : ExistsBoundaryCoordinateDatum.{u} p) : ExistsMonomialCoordinateDatum.{u} p := by
  intro K _ _ _ h _ j0 MM JJ hy hdis c hc T hT hZ hR1O hLoc _ gT πT fT hg hπ hf
  have hAT : ∀ a ∈ c.A, ∀ ha : a ∈ h.O, h.ρ ⟨a, ha⟩ ∈ T := fun a haA ha =>
    hLoc.1 (Subalgebra.mem_map.2 ⟨⟨a, ha⟩, c.chartRing_le_fractionChart haA, rfl⟩)
  obtain ⟨r, s, x, y, σ, hG⟩ := H K h j0 MM JJ hy hdis c hc T hT hZ hR1O hLoc gT πT fT hg hπ hf
    (pullback_boundaryIdeal_eq_spanIn_boundaryGenerator h hc T hT hAT)
  have hTloc : IsLocalSubalgebra T := by
    obtain ⟨R, -, j, -, -, A, -, hTA, -⟩ := hT
    exact ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms p).spec_iff.1 hTA).1
  have hR1T : ∀ a ∈ c.fractionChart, ∀ ha : a ∈ h.O, h.ρ ⟨a, ha⟩ ∈ T := fun a haR ha =>
    hLoc.1 (Subalgebra.mem_map.2 ⟨⟨a, ha⟩, haR, rfl⟩)
  have hconv : ∀ (a b : T), (∃ n : ℕ, (a : h.KH) ^ n ∈ spanIn T {(b : h.KH)}) → a ∈ (Ideal.span {b}).radical := by
    rintro a b ⟨n, hn⟩
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hn
    exact ⟨n, Ideal.mem_span_singleton'.2 ⟨t, Subtype.ext (by rw [Subalgebra.coe_mul, Subalgebra.coe_pow, ← ht]; rfl)⟩⟩
  obtain ⟨hgπ, hπg⟩ := exists_pow_mem_spanIn_unitGenerator_boundaryGenerator h hy hc T hTloc hR1O hR1T
  have hg0 : gT ≠ 0 := fun h0 => hc.gunit (hc.leO hc.unitGenerator_mem_chartRing) (by rw [← hg, h0]; rfl)
  obtain ⟨γ, α, b, hok⟩ := exists_isMonomialCoordinateDatum_of_isBoundaryCoordinateDatum T gT πT fT x y σ hG hg0
    (hconv _ _ (by rw [hg, hπ]; exact hgπ)) (hconv _ _ (by rw [hg, hπ]; exact hπg))
  exact ⟨r, s, x, y, σ, γ, α, b, hok⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
