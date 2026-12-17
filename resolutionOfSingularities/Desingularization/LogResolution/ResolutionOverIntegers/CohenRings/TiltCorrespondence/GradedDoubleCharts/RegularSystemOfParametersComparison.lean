import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedTiltOfChartRing
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
open IsLocalRing

universe u

theorem isPartOfRegularSystemOfParameters_of_isPartRegularSystemOfParameters {R : Type u} [CommRing R] [IsLocalRing R] {s : ℕ} (x : Fin s → R)
    (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.IsPartRegularSystemOfParameters x) : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters x := by
  classical
  refine ⟨h.1, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  choose c hc using fun j => IsLocalRing.residue_surjective (g j)
  have hmem : ∑ j, c j * x j ∈ maximalIdeal R :=
    Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (h.1 j)
  have hsum : (maximalIdeal R).toCotangent ⟨∑ j, c j * x j, hmem⟩ = 0 := by
    rw [← hg]
    have e1 : (⟨∑ j, c j * x j, hmem⟩ : maximalIdeal R) =
        ∑ j, c j • (⟨x j, h.1 j⟩ : maximalIdeal R) := by
      apply Subtype.ext
      simp [smul_eq_mul]
    rw [e1, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, ← hc j]
    exact (algebraMap_smul (ResidueField R) (c j) _).symm
  rw [Ideal.toCotangent_eq_zero] at hsum
  have h2 := h.2 c hsum i
  rw [← hc i]
  exact (IsLocalRing.residue_eq_zero_iff _).2 h2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
