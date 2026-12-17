import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.OpennessOfLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.AwayLocalization
universe u

theorem boundaryPointsFiniteChartCover (Λ : Type u) [CommRing Λ] : BoundaryPointsFiniteChartCover Λ := by
  intro hN K _ _ _ j F m h U hU
  classical
  haveI := hN
  have hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ := chartAxioms_of_isNoetherianRing Λ
  let Zs : Set (Subalgebra Λ K) := {x | x ∈ F.X ∧ (1 : K) ∉ F.π x ∧ ∀ i, h i ∈ x}
  have hU' : ∀ x ∈ Zs, (U x).FG ∧ U x ≤ x := fun x hx => by
    obtain ⟨hc, -, q, -, e⟩ := hU x hx.1 hx.2.1 hx.2.2
    exact ⟨hc.1, calc U x ≤ localizationAt (U x) q := Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.AwayLocalization.le_localizationAt _ _
      _ = x := e.symm⟩
  obtain ⟨⟨s0, hs0, -, hsc, hXe⟩, -⟩ := F.var
  have ht : ∀ A ∈ s0, ∃ t : Finset (Subalgebra Λ K), (∀ y ∈ t, y ∈ Zs) ∧
      ∀ x ∈ Zs, x ∈ spec A → ∃ y ∈ t, U y ≤ x := by
    intro A hA
    haveI : IsNoetherianRing A := (hB.chart (hsc A hA)).1
    exact exists_finset_le_of_mem_spec A Zs U hU'
  choose! t htZ htc using ht
  refine ⟨hs0.toFinset.biUnion t, ?_, ?_⟩
  · intro y hy
    obtain ⟨A, hA, hyA⟩ := Finset.mem_biUnion.1 hy
    exact htZ A (hs0.mem_toFinset.1 hA) y hyA
  · intro x hx h1 hh
    have hxZ : x ∈ Zs := ⟨hx, h1, hh⟩
    have hxs : x ∈ ⋃ A ∈ s0, spec A := by rw [← hXe]; exact hx
    obtain ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.1 hxs
    obtain ⟨y, hy, hle⟩ := htc A hA x hxZ hxA
    have hyZ := htZ A hA y hy
    exact ⟨y, Finset.mem_biUnion.2 ⟨A, hs0.mem_toFinset.2 hA, hy⟩,
      mem_spec_of_le_of_spec_subset hB F.var hx (hU y hyZ.1 hyZ.2.1 hyZ.2.2).2.1 hle⟩

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
