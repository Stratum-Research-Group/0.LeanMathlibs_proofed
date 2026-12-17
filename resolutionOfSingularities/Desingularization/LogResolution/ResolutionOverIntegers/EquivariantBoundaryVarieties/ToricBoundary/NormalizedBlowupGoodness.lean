import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.NormalizedBlowupChart
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem eq_of_one_mem_of_dominates (hB : ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) {V : PointSpace k K} {J : IdealSheaf k K}
    (hVv : IsNormalVariety V) (hJ : IsCoherentIdeal V J) {R S : Subalgebra k K} (hR : R ∈ V) (h1 : (1 : K) ∈ J R)
    (hS : S ∈ normalizedBlowup V J) (hSR : Dominates S R) : S = R := by
  have hVo : IsOpenSubspace V V := ⟨subset_rfl, fun R hR => hV.pt hVv hR⟩
  obtain ⟨hJR, hspan, -⟩ := hI.at_pt hVo hJ hR
  have hprin : IsPrincipalAt J R := by
    refine ⟨1, Set.Subset.antisymm (fun x hx => ?_) ?_⟩
    · have hx' : x ∈ R := hJR hx
      have : x = x * 1 := (mul_one x).symm
      rw [this]; exact MonomialCoordinates.mul_mem_spanIn hx' (Submodule.subset_span rfl)
    · rw [← hspan]; exact Submodule.span_mono (Set.singleton_subset_iff.2 h1)
  have hRN : R ∈ normalizedBlowup V J := (hN.of_princ hVv hJ hR).2 hprin
  obtain ⟨hNv, -, -, -⟩ := hN.var hVv hJ
  obtain ⟨A, -, hSA, -⟩ := hV.pt hNv hS
  have hLS : IsLocalSubalgebra S := (hB.spec_iff.1 hSA).1
  obtain ⟨O, hO, hOS⟩ := hB.val_ex hLS
  exact hNv.2 S hS R hRN O hO hOS (NormalizedBlowupChart.dominates_trans hOS hSR)

theorem isPrincipalAt_of_dominates (hB : ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) {X V : PointSpace k K} {π₀ : IdealSheaf k K} (hX : IsNormalVariety X)
    (hVX : LiesOver V X) {R S : Subalgebra k K} (hR : R ∈ V) (hLS : IsLocalSubalgebra S) (hLR : IsLocalSubalgebra R) (hSR : Dominates S R)
    (hpr : IsPrincipalAt (pullback X π₀) R) : IsPrincipalAt (pullback X π₀) S := by
  obtain ⟨g, hg⟩ := hpr
  obtain ⟨R₀, hR₀, hRR₀⟩ := hVX R hR
  have hpR : pullback X π₀ R = spanIn R (π₀ R₀) := hI.pull_at hX hR₀ hLR hRR₀
  have hpS : pullback X π₀ S = spanIn S (π₀ R₀) := hI.pull_at hX hR₀ hLS (NormalizedBlowupChart.dominates_trans hSR hRR₀)
  refine ⟨g, ?_⟩
  rw [hpS, ← MonomialCoordinates.spanIn_spanIn_of_le hSR.1 (π₀ R₀), ← hpR, hg, MonomialCoordinates.spanIn_spanIn_of_le hSR.1]

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization
