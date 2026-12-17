import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BoundedMonomialCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DisjointedDivisors

def IsMonomialCoordinateDatum {k KH : Type u} [CommRing k] [Field KH] [Algebra k KH] (T : Subalgebra k KH) [IsLocalRing T]
    {m : ℕ} (gT πT : T) (fT : Fin m → T) {r s : ℕ} (x : Fin r → T) (y : Fin m → T) (σ : Fin s ↪ Fin m)
    (γ α : Fin r → ℕ) (b : Fin m → Fin r → ℕ) : Prop :=
  (∀ i, i ∉ Set.range σ → y i = 1) ∧ (∀ l, 1 ≤ α l) ∧ (∀ l, 1 ≤ γ l) ∧
    IsRegularLocalRing T ∧ IsPartOfRegularSystemOfParameters T (Fin.append x (fun j => y (σ j))) ∧
    Ideal.span {gT} = Ideal.span {∏ l, x l ^ γ l} ∧ Ideal.span {πT} = Ideal.span {∏ l, x l ^ α l} ∧
    ∀ i, Ideal.span {fT i} = Ideal.span {(∏ l, x l ^ b i l) * y i}

def ExistsMonomialCoordinateDatum (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (h : ComponentSetting p K)
    [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] (j0 MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) (JJ : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K),
    BlowupHypotheses h j0 MM JJ → (∀ i j : Fin h.m, i ≠ j → Disjoint (h.D i.succ) (h.D j.succ)) →
    ∀ (c : ChartDatum p K h.m) (hc : IsAdaptedChartDatum h MM c), ∀ T ∈ normalizedBlowup h.FH.X j0,
      (1 : h.KH) ∉ pullback h.FH.X h.FH.π T → c.fractionChart ≤ h.O → IsLocalizationOf (residueSubalgebra h.O h.ρ c.fractionChart) T →
      ∀ [IsLocalRing T] (gT πT : T) (fT : Fin h.m → T),
      (gT : h.KH) = h.ρ ⟨c.g, hc.leO hc.unitGenerator_mem_chartRing⟩ → (πT : h.KH) = h.ρ ⟨c.π₀, hc.leO hc.πA⟩ →
      (∀ i, (fT i : h.KH) = h.ρ ⟨c.fs i, hc.leO (hc.fsA i)⟩) →
      ∃ (r s : ℕ) (x : Fin r → T) (y : Fin h.m → T) (σ : Fin s ↪ Fin h.m) (γ α : Fin r → ℕ)
        (b : Fin h.m → Fin r → ℕ), IsMonomialCoordinateDatum T gT πT fT x y σ γ α b

def MonomialExponentsBounded (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (h : ComponentSetting p K)
    [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] (j0 MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) (JJ : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K),
    BlowupHypotheses h j0 MM JJ → (∀ i j : Fin h.m, i ≠ j → Disjoint (h.D i.succ) (h.D j.succ)) →
    ∃ N : ℕ, ∀ (c : ChartDatum p K h.m) (hc : IsAdaptedChartDatum h MM c), ∀ T ∈ normalizedBlowup h.FH.X j0,
      (1 : h.KH) ∉ pullback h.FH.X h.FH.π T → c.fractionChart ≤ h.O → IsLocalizationOf (residueSubalgebra h.O h.ρ c.fractionChart) T →
      ∀ [IsLocalRing T] (gT πT : T) (fT : Fin h.m → T),
      (gT : h.KH) = h.ρ ⟨c.g, hc.leO hc.unitGenerator_mem_chartRing⟩ → (πT : h.KH) = h.ρ ⟨c.π₀, hc.leO hc.πA⟩ →
      (∀ i, (fT i : h.KH) = h.ρ ⟨c.fs i, hc.leO (hc.fsA i)⟩) →
      ∀ (r s : ℕ) (x : Fin r → T) (y : Fin h.m → T) (σ : Fin s ↪ Fin h.m) (γ α : Fin r → ℕ)
        (b : Fin h.m → Fin r → ℕ), IsMonomialCoordinateDatum T gT πT fT x y σ γ α b →
        (∀ l, α l ≤ N) ∧ ∀ i l, b i l ≤ N

theorem existsBoundedMonomialCoordinates_of_monomialExponentsBounded (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] (hP : ExistsMonomialCoordinateDatum.{u} p) (hB : MonomialExponentsBounded.{u} p) : ExistsBoundedMonomialCoordinates.{u} p := by
  intro K _ _ _ h _ j0 MM JJ hy hdis
  obtain ⟨N, hN⟩ := hB K h j0 MM JJ hy hdis
  refine ⟨N, fun c hc T hT hZ hR1O hLoc _ gT πT fT hg hπ hf => ?_⟩
  obtain ⟨r, s, x, y, σ, γ, α, b, hok⟩ := hP K h j0 MM JJ hy hdis c hc T hT hZ hR1O hLoc gT πT fT hg hπ hf
  obtain ⟨hαN, hbN⟩ := hN c hc T hT hZ hR1O hLoc gT πT fT hg hπ hf r s x y σ γ α b hok
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hok
  exact ⟨r, s, x, y, σ, γ, α, b, h1, h2, h3, hαN, hbN, h4, h5, h6, h7, h8⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
