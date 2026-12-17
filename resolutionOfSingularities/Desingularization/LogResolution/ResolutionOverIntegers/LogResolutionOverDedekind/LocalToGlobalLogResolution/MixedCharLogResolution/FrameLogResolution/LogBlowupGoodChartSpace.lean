import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.GoodBoundaryPointsOfBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.CenteredChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ToricChartPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.GoodChartPointsOverPowerSeries
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ChartMonomialExpansionPowerSeries
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RegularityOfSncCharts
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ResidueCharNonUnit
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonoidAdjoinDifferences
universe u

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem logBlowupPreservesGoodChartSpace : LogBlowupPreservesGoodChartSpace.{u} p := by
  intro K _ _ _ F m D V J hV hJ hmono hcos
  have hVfull := hV
  obtain ⟨hFok, hDiv, hVv, hOver, hpts⟩ := hV
  have hB := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms p
  have hVr := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties p
  have hN := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.normalizedBlowupProperties p
  have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties p
  have hM := chartMonomialExpansionProperties_powerSeriesBaseRing p
  have hG := chartPointGoodAndSncIffFree_powerSeriesBaseRing p hM
  have hSaturatedToricChart := toricChartOfSaturatedExtension_powerSeriesBaseRing p hM
  have : IsNoetherianRing (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.isNoetherianRing p
  have hSR : IsRegularLocalRingOfSnc (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.isRegularLocalRingOfSnc _
  have hp : Nat.Prime p.p := Fact.out
  have hpu : ¬ IsUnit ((p : ℕ) : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := by
    have h := F.p_nonunit
    rwa [hFok.1] at h
  have hVV : IsOpenSubspace V V := ⟨subset_rfl, fun R hR => hVr.pt hVv hR⟩
  have hdt : ∀ {R₀ R₁ R₂ : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K},
      Dominates R₂ R₁ → Dominates R₁ R₀ → Dominates R₂ R₀ :=
    fun h₁ h₀ => ⟨h₀.1.trans h₁.1, h₀.2.trans h₁.2⟩
  have hπ : ∀ R ∈ V, ∀ R₁ : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, IsLocalSubalgebra R₁ → Dominates R₁ R →
      pullback F.X F.π R₁ = spanIn R₁ (pullback F.X F.π R) := by
    intro R hR R₁ hloc hd
    obtain ⟨R0, hR0, hRR0⟩ := hOver R hR
    have hptR : IsChartPoint R := by
      obtain ⟨A, hA, hRA, -⟩ := hVr.pt hVv hR
      exact ⟨A, hA, hRA⟩
    have hlocR := (hB.pt hptR).1
    rw [hI.pull_at F.var hR0 hloc (hdt hd hRR0), hI.pull_at F.var hR0 hlocR hRR0,
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogBlowupSequence.spanIn_spanIn_of_le hd.1]
  have hJsp : ∀ R ∈ V, spanIn R (J R) = J R := fun R hR => (hI.at_pt hVV hJ hR).2.1
  have hJsub : ∀ R ∈ V, J R ⊆ R := fun R hR => (hI.at_pt hVV hJ hR).1
  have hoff : ∀ R ∈ V, (1 : K) ∈ pullback F.X F.π R → R ∈ normalizedBlowup V J := by
    intro R hR h1
    obtain ⟨-, n, hn⟩ := hcos R hR h1
    rw [one_pow, hJsp R hR] at hn
    refine (hN.of_princ hVv hJ hR).2 ⟨1, ?_⟩
    apply Set.Subset.antisymm
    · intro x hx
      exact Submodule.mem_span_singleton.2
        ⟨⟨x, hJsub R hR hx⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]⟩
    · intro x hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [← hJsp R hR]
      exact Submodule.smul_mem _ c (Submodule.subset_span hn)
  have hnv : IsNormalVariety (normalizedBlowup V J) := (hN.var hVv hJ).1
  refine ⟨⟨hFok, hDiv, hnv, ?_, ?_⟩, fun R hR h1 => hoff R hR h1⟩
  · intro R₁ hR₁
    obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := hR₁
    obtain ⟨R0, hR0, hd0⟩ := hOver R hR
    exact ⟨R0, hR0, hdt hd hd0⟩
  · intro R₁ hR₁
    have hR₁' := hR₁
    obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := hR₁'
    by_cases h1 : (1 : K) ∈ pullback F.X F.π R
    · have hRn := hoff R hR h1
      have hptR₁ : IsChartPoint R₁ := by
        obtain ⟨A, hA, hRA, -⟩ := hVr.pt hnv hR₁
        exact ⟨A, hA, hRA⟩
      have heq : R₁ = R := hVr.dom_eq hnv hR₁ hRn (hB.pt hptR₁).1 ⟨le_rfl, subset_rfl⟩ hd
      rw [heq]
      exact hpts R hR
    · obtain ⟨A, r, Q, e, α, β, hA, hRA, ⟨T⟩, hbd, hαN, hcent⟩ :=
        exists_centered_chart p K F D V hVfull R hR h1
      exact isGoodBoundaryPoint_of_mem_normalizedBlowup hB hVr hN hM hG hSaturatedToricChart hSR hp hpu hVv hJ hmono hcos (fun R hR => (hpts R hR).1)
        hπ hJsp hR hA hRA T hbd hαN hcent.2.1 hR₁ hd

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
