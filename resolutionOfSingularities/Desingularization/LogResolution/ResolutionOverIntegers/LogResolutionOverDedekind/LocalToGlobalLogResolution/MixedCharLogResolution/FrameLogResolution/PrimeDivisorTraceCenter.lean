import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.EquationOrderOneAlongTrace
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.AuslanderBuchsbaum
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LabelledSncCoordinates

def PrimeDivisorOfEquationIsTraceCenter (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (h : ComponentSetting p K)
    [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] (j0 MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) (JJ : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K),
    BlowupHypotheses h j0 MM JJ → (∀ i j : Fin h.m, i ≠ j → Disjoint (h.D i.succ) (h.D j.succ)) →
    ∀ (c : ChartDatum p K h.m) (hc : IsAdaptedChartDatum h MM c), ∀ T ∈ normalizedBlowup h.FH.X j0,
      (1 : h.KH) ∉ pullback h.FH.X h.FH.π T → c.fractionChart ≤ h.O → IsLocalizationOf (residueSubalgebra h.O h.ρ c.fractionChart) T →
      ∀ [IsLocalRing T] (gT πT : T) (fT : Fin h.m → T),
      (gT : h.KH) = h.ρ ⟨c.g, hc.leO hc.unitGenerator_mem_chartRing⟩ → (πT : h.KH) = h.ρ ⟨c.π₀, hc.leO hc.πA⟩ →
      (∀ i, (fT i : h.KH) = h.ρ ⟨c.fs i, hc.leO (hc.fsA i)⟩) →
      pullback h.FH.X h.FH.π T = spanIn T {h.ρ ⟨c.π₀, hc.leO hc.πA⟩} → πT ≠ 0 → (∀ i, fT i ≠ 0) →
      ∀ i (x : T), Prime x → x ∣ fT i → ¬ x ∣ πT →
        ∃ S ∈ traceDivisors h.F h.D h.O h.ρ i, T ≤ S ∧ ∀ t : T, (t : h.KH) ∈ nonUnitsIn S → x ∣ t

theorem zeroLocusEquationSubsetBoundaryUnionTrace_of_primeDivisorOfEquationIsTraceCenter (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] (H : PrimeDivisorOfEquationIsTraceCenter.{u} p) : ZeroLocusEquationSubsetBoundaryUnionTrace.{u} p := by
  intro K _ _ _ h _ j0 MM JJ hy hdis c hc T hT hZ hR1O hLoc _ gT πT fT hg hπ hf hpull hπ0 hf0 i P hP hfP
  have hW' : IsNormalVariety (normalizedBlowup h.FH.X j0) := ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.normalizedBlowupProperties p).var h.FH.var hy.q.1).1
  have hIsPt : IsChartPoint T := by
    obtain ⟨A, hA, hTA, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.varietyProperties p).pt hW' hT
    exact ⟨A, hA, hTA⟩
  have : IsNoetherianRing (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.isNoetherianRing p
  have : IsNoetherianRing T := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.MonomialPowerIdeal.isNoetherianRing_of_isChartPoint hIsPt
  obtain ⟨⟨C, hC⟩, -⟩ := hy.sncH T hT hZ
  have hreg : IsRegularLocalRing T :=
    MonomialDegreeIdeal.isRegularLocalRing _ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.MonomialPowerIdeal.maximalIdealGenerators_mem_maximalIdeal C hC) (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.MonomialPowerIdeal.span_maximalIdealGenerators C hC) C.dim
  have hufd : UniqueFactorizationMonoid T := (UniqueFactorizationRegularLocal.isDomain_and_uniqueFactorizationMonoid_of_isRegularLocalRing T).2
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod (hf0 i)
  have hprod : (UniqueFactorizationMonoid.factors (fT i)).prod ∈ P := by
    have e : (UniqueFactorizationMonoid.factors (fT i)).prod = fT i * ((u⁻¹ : Tˣ) : T) :=
      (Units.eq_mul_inv_iff_mul_eq u).mpr hu
    rw [e]
    exact P.mul_mem_right _ hfP
  obtain ⟨x, hx, hxP⟩ := (Ideal.IsPrime.multiset_prod_mem_iff_exists_mem hP _).mp hprod
  have hxp : Prime x := UniqueFactorizationMonoid.prime_of_factor x hx
  have hxd : x ∣ fT i := UniqueFactorizationMonoid.dvd_of_mem_factors hx
  by_cases hxπ : x ∣ πT
  · left
    obtain ⟨d, hd⟩ := hxπ
    rw [hd]
    exact P.mul_mem_right _ hxP
  · right
    obtain ⟨S, hS, hTS, hcen⟩ := H K h j0 MM JJ hy hdis c hc T hT hZ hR1O hLoc gT πT fT hg hπ hf hpull hπ0 hf0 i x
      hxp hxd hxπ
    refine ⟨S, hS, hTS, fun t ht => ?_⟩
    obtain ⟨d, hd⟩ := hcen t ht
    rw [hd]
    exact P.mul_mem_right _ hxP

theorem existsLabelledSncCoordinates_of_primeDivisorOfEquationIsTraceCenter (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] (H : PrimeDivisorOfEquationIsTraceCenter.{u} p) : ExistsLabelledSncCoordinates.{u} p :=
  existsLabelledSncCoordinates_of_zeroLocusEquationSubsetBoundaryUnionTrace p (zeroLocusEquationSubsetBoundaryUnionTrace_of_primeDivisorOfEquationIsTraceCenter p H)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
