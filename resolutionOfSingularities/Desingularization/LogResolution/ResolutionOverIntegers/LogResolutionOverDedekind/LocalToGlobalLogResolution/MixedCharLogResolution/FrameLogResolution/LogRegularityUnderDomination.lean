import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.StarIdealBlowupCharts
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StarSubdivisionChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.BoundaryOrder Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.LogChartCombinatorics
open Desingularization.LogResolution.BirationalAlgebra.LogCharts (laurentMonomial)
open Desingularization.LogResolution.BirationalAlgebra.ToricFans (IsFacetFunctional IsFace saturationClosure StarSubdivisionNormalFan)
universe u

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isUnitIn_of_one_mem_radicalIn {R : Subalgebra k K} {m : K} (h : (1 : K) ∈ radicalIn R {m}) (hm : m ∈ R) : IsUnitIn R m := by
  obtain ⟨-, n, hn⟩ := h
  rw [one_pow] at hn
  obtain ⟨g, hg⟩ := Submodule.mem_span_singleton.mp hn
  have hg' : (g : K) * m = 1 := hg
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hg'
    exact zero_ne_one hg'
  refine ⟨hm, hm0, ?_⟩
  have : m⁻¹ = (g : K) := by
    rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ hm0]
    exact hg'
  rw [this]
  exact g.2

theorem one_mem_radicalIn_of_isUnitIn {R : Subalgebra k K} {m : K} (h : IsUnitIn R m) : (1 : K) ∈ radicalIn R {m} :=
  ⟨R.one_mem, 1, by
    rw [one_pow]
    exact Submodule.mem_span_singleton.mpr ⟨⟨m⁻¹, h.2.2⟩, by
      change m⁻¹ * m = 1
      exact inv_mul_cancel₀ h.2.1⟩⟩

theorem one_mem_of_one_mem_radicalIn {πb : IdealSheaf k K} {R : Subalgebra k K} (hs : spanIn R (πb R) = πb R)
    (h : (1 : K) ∈ radicalIn R (πb R)) : (1 : K) ∈ πb R := by
  obtain ⟨-, n, hn⟩ := h
  rw [one_pow] at hn
  rwa [hs] at hn

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StarSubdivisionChart
