import Desingularization.LogResolution.StableChartRefinement.MultiplicativelyIndependentValues
import Desingularization.LogResolution.StableChartRefinement.StabilityProperties
import Desingularization.LogResolution.ValuationCharts.NewtonIteration
open IntermediateField MvPolynomial Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace PushedPoint
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω}

theorem norm_le_one_and_mem_of_mem_centerRing (C : ValuationChart (normValuation Ω) K) {f : Ω} (hf : f ∈ C.R) : ‖f‖ ≤ 1 ∧ f ∈ K := by
  obtain ⟨κ0, B, hB, hR⟩ := C.aff
  have hf' : f ∈ centerLocalization (normValuation Ω) B := by rw [← hR]; exact hf
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hf'
  have hgK : g ∈ K := (hB.2.2 g).2 ⟨g, hg, 1, one_mem _, by simp⟩
  have hhK : h ∈ K := (hB.2.2 h).2 ⟨h, hh, 1, one_mem _, by simp⟩
  refine ⟨?_, div_mem hgK hhK⟩
  have h1 : ‖h‖ = 1 := by
    have := congrArg (fun z : ℝ≥0 => (z : ℝ)) hh1; simpa using this
  have h2 : ‖g‖ ≤ 1 := by
    have := NNReal.coe_le_coe.2 (hB.2.1 g hg); simpa using this
  rw [norm_div, h1, div_one]; exact h2

theorem norm_le_one_of_mem_centerRing (C : ValuationChart (normValuation Ω) K) {f : Ω} (hf : f ∈ C.R) : ‖f‖ ≤ 1 := (norm_le_one_and_mem_of_mem_centerRing C hf).1

theorem mem_of_mem_centerRing (C : ValuationChart (normValuation Ω) K) {f : Ω} (hf : f ∈ C.R) : f ∈ K := (norm_le_one_and_mem_of_mem_centerRing C hf).2

theorem centerLocalization_subset_centerRing (C : ValuationChart (normValuation Ω) K) : centerLocalization (normValuation Ω) C.R ⊆ C.R := by
  obtain ⟨κ0, B, hB, hR⟩ := C.aff
  rintro f ⟨g, hg, h, hh, hh1, rfl⟩
  have hg' : g ∈ centerLocalization (normValuation Ω) B := by rw [← hR]; exact hg
  have hh' : h ∈ centerLocalization (normValuation Ω) B := by rw [← hR]; exact hh
  obtain ⟨g1, hg1, g2, hg2, hg21, rfl⟩ := hg'
  obtain ⟨h1, hh1', h2, hh2, hh21, rfl⟩ := hh'
  show _ ∈ (C.R : Set Ω)
  rw [hR]
  have hg20 : g2 ≠ 0 := by intro e; rw [e, map_zero] at hg21; exact zero_ne_one hg21
  have hh20 : h2 ≠ 0 := by intro e; rw [e, map_zero] at hh21; exact zero_ne_one hh21
  have hh1n : normValuation Ω h1 = 1 := by
    rw [map_div₀, hh21, div_one] at hh1; exact hh1
  have hh10 : h1 ≠ 0 := by intro e; rw [e, map_zero] at hh1n; exact zero_ne_one hh1n
  refine ⟨g1 * h2, mul_mem hg1 hh2, g2 * h1, mul_mem hg2 hh1', by rw [map_mul, hg21, hh1n, one_mul], ?_⟩
  field_simp

theorem mem_localHenselization_of_mem_centerRing [CompleteSpace Ω] [IsAlgClosed Ω] (C : ValuationChart (normValuation Ω) K) (hC : C.IsCenterOfFiniteType κg) {f : Ω} (hf : f ∈ C.R) :
    f ∈ localHenselization κg (normValuation Ω) C.R := by
  have hle : ∀ g ∈ C.R, g ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.centerSubring (normValuation Ω) C.R := fun g hg =>
    (Desingularization.LogResolution.ThickLocalUniformization.henselValues.mem_centerSubring_iff _ _ _).2 (le_centerSubalgebra (w := normValuation Ω) C.R hg)
  unfold localHenselization; rw [Desingularization.LogResolution.ThickLocalUniformization.henselValues.localHenselizationOver_eq]
  exact Desingularization.LogResolution.ThickLocalUniformization.henselValues.le_subring (fun c hc => hle c (mem_centerRing_of_isCenterOfFiniteType hC c hc)) (hle f hf)

theorem localHenselization_subset_closure [CompleteSpace Ω] [IsAlgClosed Ω] (C : ValuationChart (normValuation Ω) K) :
    localHenselization κg (normValuation Ω) C.R ⊆ closure (K : Set Ω) := by
  unfold localHenselization; rw [Desingularization.LogResolution.ThickLocalUniformization.henselValues.localHenselizationOver_eq]
  have h : ∀ g ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.centerSubring (normValuation Ω) C.R, g ∈ C.R := fun g hg =>
    centerLocalization_subset_centerRing C ((Desingularization.LogResolution.ThickLocalUniformization.henselValues.mem_centerSubring_iff _ _ _).1 hg)
  exact Desingularization.LogResolution.ThickLocalUniformization.henselValues.henselValues_subset_closure (fun x hx => norm_le_one_of_mem_centerRing C (h x hx)) K.toSubfield (fun x hx => mem_of_mem_centerRing C (h x hx))

end PushedPoint
end Desingularization.LogResolution.PushedBall
