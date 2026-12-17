import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrincipleProperties
import Mathlib.RingTheory.GradedAlgebra.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation

theorem exists_mem_span_singleton_eq_of_span_eq {R : Type*} [CommRing R] [IsLocalRing R] (G : Set R) (x : R)
    (h : Ideal.span G = Ideal.span {x}) (hG : G.Nonempty) :
    ∃ g ∈ G, Ideal.span {g} = Ideal.span {x} := by
  by_cases hall : ∀ g ∈ G, g ∈ IsLocalRing.maximalIdeal R • Ideal.span {x}
  · have hle : Ideal.span {x} ≤ IsLocalRing.maximalIdeal R • Ideal.span {x} := by
      have h1 : Ideal.span G ≤ IsLocalRing.maximalIdeal R • Ideal.span {x} :=
        Ideal.span_le.mpr hall
      rwa [h] at h1
    have hbot : Ideal.span {x} = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (IsLocalRing.maximalIdeal R) _
        (Submodule.fg_span_singleton x) hle (IsLocalRing.maximalIdeal_le_jacobson _)
    obtain ⟨g, hg⟩ := hG
    refine ⟨g, hg, ?_⟩
    have hmem : g ∈ Ideal.span {x} := h ▸ Ideal.subset_span hg
    rw [hbot] at hmem ⊢
    rw [Ideal.span_singleton_eq_bot]
    simpa using hmem
  · push Not at hall
    obtain ⟨g, hg, hgm⟩ := hall
    refine ⟨g, hg, ?_⟩
    have hmem : g ∈ Ideal.span {x} := h ▸ Ideal.subset_span hg
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hmem
    have hs : IsUnit s := by
      by_contra hs
      apply hgm
      exact Submodule.smul_mem_smul ((IsLocalRing.mem_maximalIdeal s).mpr hs)
        (Ideal.mem_span_singleton_self x)
    exact Ideal.span_singleton_mul_left_unit hs x

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation
