import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogChartCombinatorics
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.LogChartCombinatorics
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.BoundaryOrder
open Desingularization.LogResolution.BirationalAlgebra.LogCharts (laurentMonomial)
open Desingularization.LogResolution.BirationalAlgebra.ToricFans (IsFacetFunctional IsFace saturationClosure StarSubdivisionNormalFan)
universe u

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {X : PointSpace k K} {π₀ : IdealSheaf k K} {T : EtaleChartStructure k}
  {V : PointSpace k K} {η : Subalgebra k K} {w : components V (pullback X π₀) η → ℚ} {A : Subalgebra k K}
  {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K}
  {a₀ : Fin r → ℤ}

theorem spanIn_spanIn_of_le {R₀ R₁ : Subalgebra k K} (hle : R₀ ≤ R₁) (S : Set K) :
    spanIn R₁ (spanIn R₀ S) = spanIn R₁ S := by
  apply Set.Subset.antisymm
  · have h := spanIn_subset_spanIn_of_le hle S
    unfold spanIn at h ⊢
    exact Submodule.span_le.mpr h
  · unfold spanIn
    exact Submodule.span_mono (Submodule.subset_span)

theorem radicalIn_pullback_eq_radicalIn_laurentMonomial (hB : ChartAxioms k) (hI : IdealSheafProperties k) (hGS : IsGoodLogSetting X π₀ V)
    (hch : IsToricLogChart T (pullback X π₀) A e Q y W a₀) (hAV : spec A ⊆ V) {R₁ : Subalgebra k K} (hloc : IsLocalSubalgebra R₁)
    (hAR₁ : A ≤ R₁) : radicalIn R₁ (pullback X π₀ R₁) = radicalIn R₁ {laurentMonomial e a₀} := by
  obtain ⟨RA, ⟨hRA, hdom⟩, -⟩ := hB.centre hloc hAR₁
  have hRAV := hAV hRA
  obtain ⟨RX, hRX, hdomX⟩ := hGS.2.2.2.1 RA hRAV
  have hlocA : IsLocalSubalgebra RA := (hB.spec_iff.mp hRA).1
  have h1 := hI.pull_at (J := π₀) hGS.1 hRX hlocA hdomX
  have h2 := hI.pull_at (J := π₀) hGS.1 hRX hloc (NormalAffineChart.dominates_trans hdom hdomX)
  have hrad := hch.2.2.2.2.2.2.2.2 RA hRA
  have ht := radicalIn_spanIn_eq_of_le hdom.1 (pullback_subset_of_isGoodLogSetting hGS RA)
    (le_of_mem_spec hRA (laurentMonomial_mem_of_isToricLogChart hch hch.2.2.2.2.2.2.1)) hrad
  rw [h1, spanIn_spanIn_of_le hdom.1] at ht
  rw [h2]
  exact ht
end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.LogChartCombinatorics
