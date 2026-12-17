import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BlowupChartGenerator
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartDatumCover

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses

def ExistsLocalChartDatum (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (h : ComponentSetting p K)
    [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] (j0 MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) (JJ : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K),
    BlowupHypotheses h j0 MM JJ →
    ∀ A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A → spec A ⊆ h.Wa →
    ∀ R ∈ spec A, R ≤ h.O → (1 : K) ∉ pullback h.F.X h.F.π R →
      ∃ b ∈ A, b ≠ 0 ∧ IsUnitIn R b ∧ ∃ c : ChartDatum p K h.m, c.A = away A b ∧ IsChartDatumWithUnitGenerator h MM c

variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]

def goodAwayElements (h : ComponentSetting p K) (MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) (A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) : Set K :=
  {b | b ∈ A ∧ b ≠ 0 ∧ ∃ c : ChartDatum p K h.m, c.A = away A b ∧ IsChartDatumWithUnitGenerator h MM c}

theorem exists_finite_chartDatum_cover_of_existsLocalChartDatum (hL : ExistsLocalChartDatum.{u} p) {h : ComponentSetting p K} [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH]
    {j0 MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH} {JJ : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (H : BlowupHypotheses h j0 MM JJ) :
    ∃ C0 : Set (ChartDatum p K h.m), C0.Finite ∧ (∀ c ∈ C0, IsChartDatumWithUnitGenerator h MM c) ∧
      ∀ R ∈ h.Wa, R ≤ h.O → (1 : K) ∉ pullback h.F.X h.F.π R → ∃ c ∈ C0, R ∈ spec c.A := by
  have hb : ChartAxioms (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms p
  obtain ⟨⟨s, hsfin, -, hsch, hWs⟩, -⟩ := ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties p).var h.model).1
  have hT : ∀ A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, ∃ T' : Set K, A ∈ s → (T' ⊆ goodAwayElements h MM A ∧ T'.Finite ∧
      ∀ R ∈ spec A, (∃ f ∈ goodAwayElements h MM A, IsUnitIn R f) → ∃ f ∈ T', IsUnitIn R f) := by
    intro A
    by_cases hA : A ∈ s
    · obtain ⟨T', h1, h2, h3⟩ := hb.qc (hsch A hA) (fun x (hx : x ∈ goodAwayElements h MM A) => hx.1)
      exact ⟨T', fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨∅, fun h' => absurd h' hA⟩
  choose T' hT' using hT
  have hc : ∀ (A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (b : K), ∃ c : ChartDatum p K h.m,
      b ∈ goodAwayElements h MM A → c.A = away A b ∧ IsChartDatumWithUnitGenerator h MM c := by
    intro A b
    by_cases hb' : b ∈ goodAwayElements h MM A
    · obtain ⟨-, -, c, hc1, hc2⟩ := hb'
      exact ⟨c, fun _ => ⟨hc1, hc2⟩⟩
    · exact ⟨⟨A, ∅, 0, 0, 0, 0⟩, fun h' => absurd h' hb'⟩
  choose cOf hcOf using hc
  refine ⟨⋃ A ∈ s, cOf A '' T' A, hsfin.biUnion fun A hA => (hT' A hA).2.1.image _, ?_, ?_⟩
  · intro c hc'
    simp only [Set.mem_iUnion, Set.mem_image] at hc'
    obtain ⟨A, hA, b, hbT, rfl⟩ := hc'
    exact (hcOf A b ((hT' A hA).1 hbT)).2
  · intro R hRW hRO hRZ
    have hRW' := hRW
    rw [hWs] at hRW'
    simp only [Set.mem_iUnion] at hRW'
    obtain ⟨A, hA, hRA⟩ := hRW'
    have hAW : spec A ⊆ h.Wa := by
      rw [hWs]
      exact Set.subset_biUnion_of_mem (u := fun A => spec A) hA
    obtain ⟨b, hbA, hb0, hbU, c, hcA, hcP⟩ := hL K h j0 MM JJ H A (hsch A hA) hAW R hRA hRO hRZ
    obtain ⟨b', hb'T, hb'U⟩ := (hT' A hA).2.2 R hRA ⟨b, ⟨hbA, hb0, c, hcA, hcP⟩, hbU⟩
    have hb'G := (hT' A hA).1 hb'T
    refine ⟨cOf A b', Set.mem_biUnion hA (Set.mem_image_of_mem _ hb'T), ?_⟩
    rw [(hcOf A b' hb'G).1, (hb.away_chart (hsch A hA) hb'G.1 hb'G.2.1).2]
    exact ⟨hRA, hb'U⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartDatumCover
