import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ComponentConductor
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SaturationExtension
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

noncomputable section

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

structure ChartDatum (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (m : ℕ) where
  A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K
  S : Set K
  f : K
  g : K
  π₀ : K
  fs : Fin m → K

variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]

abbrev ChartDatum.fractionChart {m : ℕ} (c : ChartDatum p K m) : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K := adjoinFractions c.A c.S c.g

abbrev ChartDatum.blowupChart {m : ℕ} (c : ChartDatum p K m) (e : ℕ) : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K := adjoinFractions c.fractionChart {c.f} (c.g ^ e)

theorem ChartDatum.div_pow_mem_blowupChart {m : ℕ} (c : ChartDatum p K m) (e : ℕ) : c.f / c.g ^ e ∈ c.blowupChart e :=
  Algebra.subset_adjoin (Or.inr ⟨c.f, rfl, rfl⟩)

theorem ChartDatum.chartRing_le_fractionChart {m : ℕ} (c : ChartDatum p K m) : c.A ≤ c.fractionChart :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem ChartDatum.fractionChart_le_blowupChart {m : ℕ} (c : ChartDatum p K m) (e : ℕ) : c.fractionChart ≤ c.blowupChart e :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

def ChartDatum.quotientCoordinate {m : ℕ} (c : ChartDatum p K m) (e : ℕ) : c.blowupChart e := ⟨c.f / c.g ^ e, c.div_pow_mem_blowupChart e⟩

structure IsAdaptedChartDatum (h : ComponentSetting p K) (MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) (c : ChartDatum p K h.m) : Prop where
  chart : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart c.A
  noeth : IsNoetherianRing c.A
  inWa : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c.A ⊆ h.Wa
  leO : c.A ≤ h.O
  off : ∀ R ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c.A, h.OffOtherComponents R
  sfin : c.S.Finite
  sA : c.S ⊆ c.A
  fS : c.f ∈ c.S
  f0 : c.f ≠ 0
  gS : c.g ∈ c.S
  g0 : c.g ≠ 0
  πA : c.π₀ ∈ c.A
  fsA : ∀ i, c.fs i ∈ c.A
  divO : ∀ R ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c.A, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal (h.D 0) R = spanIn R {c.f}
  preJ : ∀ R ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c.A, componentPreimage h.O h.ρ (h.blowupCenterIdeal MM) R = spanIn R c.S
  gunit : ∀ hg : c.g ∈ h.O, h.ρ ⟨c.g, hg⟩ ≠ 0
  πgen : ∀ R ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c.A, pullback h.F.X h.F.π R = spanIn R {c.π₀}
  divs : ∀ i, ∀ R ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c.A, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal (h.D i.succ \ {h.O}) R = spanIn R {c.fs i}

theorem IsAdaptedChartDatum.componentEquation_mem_chartRing {h : ComponentSetting p K} {MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH} {c : ChartDatum p K h.m} (hc : IsAdaptedChartDatum h MM c) :
    c.f ∈ c.A := hc.sA hc.fS

theorem IsAdaptedChartDatum.unitGenerator_mem_chartRing {h : ComponentSetting p K} {MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH} {c : ChartDatum p K h.m} (hc : IsAdaptedChartDatum h MM c) :
    c.g ∈ c.A := hc.sA hc.gS

structure BlowupHypotheses (h : ComponentSetting p K) (j0 MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) (JJ : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) : Prop where
  snc : ∀ R ∈ h.Wa, (1 : K) ∉ pullback h.F.X h.F.π R → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors (pullback h.F.X h.F.π) (fun i => h.D i.succ) R
  pr : ∀ R ∈ h.Wa, IsPrincipalAt (pullback h.F.X h.F.π) R
  sep : ∀ R ∈ h.Wa, ∀ O' ∈ h.D 0, O' ≠ h.O → ¬ (R ≤ h.O ∧ R ≤ O')
  q : h.FH.IsAdmissibleIdeal h.FH.X j0
  sncH : ∀ S ∈ normalizedBlowup h.FH.X j0, (1 : h.KH) ∉ pullback h.FH.X h.FH.π S →
      Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors (pullback h.FH.X h.FH.π) (traceDivisors h.F h.D h.O h.ρ) S
  prH : ∀ S ∈ normalizedBlowup h.FH.X j0, IsPrincipalAt (pullback h.closure conductor) S ∧ IsPrincipalAt (pullback h.FH.X h.FH.π) S
  bl : blowup h.closure (h.blowupCenterIdeal MM) = normalizedBlowup h.FH.X j0
  cs1 : IsCosupportedIn h.closure (h.blowupCenterIdeal MM) h.boundaryIdealOnClosure
  cs2 : IsCosupportedIn h.closure h.boundaryIdealOnClosure (h.blowupCenterIdeal MM)
  idl : IsCoherentIdeal h.Wa JJ
  jj : ∀ R ∈ h.Wa, h.OffOtherComponents R → JJ R = componentPreimage h.O h.ρ (h.blowupCenterIdeal MM) R

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses

end
