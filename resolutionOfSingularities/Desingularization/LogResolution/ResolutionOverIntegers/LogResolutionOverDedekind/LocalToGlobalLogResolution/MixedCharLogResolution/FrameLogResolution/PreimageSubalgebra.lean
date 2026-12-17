import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.CoherentPullbackAlong
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.NormalizedClosureProperties
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.HomogeneousChartOfNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HypersurfaceFrameExistence

section
variable {Λ : Type u} [CommRing Λ] {L M : Type u} [Field L] [Algebra Λ L] [Field M] [Algebra Λ M]
  {ξ : Subalgebra Λ L} {ρ : ξ →ₐ[Λ] M}

theorem mem_spec_normalization_imagePoint_of_isNormalVariety (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms Λ) (hv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalVarietyAxioms Λ) (hnf : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizationIsFiniteChart Λ) (hker : ∀ x : ξ, ρ x = 0 ↔ ¬ IsUnitIn ξ (x : L))
    (hsurj : Function.Surjective ρ) {X : PointSpace Λ L} (hX : IsNormalVariety X) (hξX : ξ ∈ X)
    {A₀ : Subalgebra Λ L} (hA₀ : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A₀) (hA₀ξ : A₀ ≤ ξ) {R : Subalgebra Λ M}
    (hR : R ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (imagePoint ξ ρ A₀))) {R₁ : Subalgebra Λ L} (hR₁s : R₁ ∈ spec A₀)
    (hd₁ : Dominates (preimageSubalgebra ρ R) R₁) {A : Subalgebra Λ L} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hR₁A : R₁ ∈ spec A)
    (hAX : spec A ⊆ X) (hA₀X : spec A₀ ⊆ X) :
    A ≤ ξ ∧ R ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (imagePoint ξ ρ A)) := by
  have hD₀ := (Normalization.isNormalAffineChart_normalization_imagePoint hb hv hnf hker hsurj hX hξX hA₀ hA₀X hA₀ξ).1
  have hRn : IsNormal R := (hb.pt ⟨_, hD₀, hR⟩).2.1
  have hAR₁ : A ≤ R₁ := RadiusTorsor.le_of_mem_spec hR₁A
  have hR₁Q : R₁ ≤ preimageSubalgebra ρ R := hd₁.1
  have hAξ : A ≤ ξ := hAR₁.trans (hR₁Q.trans comap_le)
  obtain ⟨f, -, g, hgA, -, hgU, heq⟩ := hb.refine hA₀ hA hR₁s hR₁A
  have hCR₁ : away A g ≤ R₁ := Algebra.adjoin_le (by
    rintro x (hx | hx)
    · exact hAR₁ hx
    · rw [Set.mem_singleton_iff.1 hx]; exact hgU.2.2)
  have hDc := (Normalization.isNormalAffineChart_normalization_imagePoint hb hv hnf hker hsurj hX hξX hA hAX hAξ).1
  have hA₀C : A₀ ≤ away A g := by
    rw [← heq]; exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hD₀C : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (imagePoint ξ ρ A₀) ≤ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (imagePoint ξ ρ (away A g)) :=
    RadiusTorsor.normalization_mono (imagePoint_mono hA₀C)
  have hCR : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (imagePoint ξ ρ (away A g)) ≤ R :=
    RadiusTorsor.normalization_le_of_le (imagePoint_le_of_le_comap (hCR₁.trans hR₁Q)) hRn
  have hRC : R ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (imagePoint ξ ρ (away A g))) := hb.mid hR hD₀C hCR
  have hgξ : g ∈ ξ := hAξ hgA
  have hg0 : g ≠ 0 := hgU.2.1
  have hgUξ : IsUnitIn ξ g := ⟨hgξ, hg0, (hR₁Q.trans comap_le) hgU.2.2⟩
  have hg'D : ρ ⟨g, hgξ⟩ ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (imagePoint ξ ρ A) := RadiusTorsor.le_normalization _ (apply_mem_imagePoint hAξ hgA)
  have hg'0 : ρ ⟨g, hgξ⟩ ≠ 0 := fun h => (hker _).1 h hgUξ
  obtain ⟨hAw, hspec⟩ := hb.away_chart hDc hg'D hg'0
  have hCw : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (imagePoint ξ ρ (away A g)) ≤ away (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (imagePoint ξ ρ A)) (ρ ⟨g, hgξ⟩) := by
    refine RadiusTorsor.normalization_le_of_le ?_ hAw.2.2
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨n, hn⟩ := (hb.mem_away hgA hg0).1 hy
    refine (hb.mem_away hg'D hg'0).2 ⟨n, ?_⟩
    have he : ρ ⟨g, hgξ⟩ ^ n * ρ y = ρ ⟨g ^ n * y, hAξ hn⟩ := by
      rw [← map_pow, ← map_mul]; rfl
    show ρ ⟨g, hgξ⟩ ^ n * ρ y ∈ _
    rw [he]
    exact RadiusTorsor.le_normalization _ (apply_mem_imagePoint hAξ hn)
  have hwR : away (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (imagePoint ξ ρ A)) (ρ ⟨g, hgξ⟩) ≤ R := by
    apply Algebra.adjoin_le
    rintro x (hx | hx)
    · exact RadiusTorsor.normalization_le_of_le (imagePoint_le_of_le_comap (hAR₁.trans hR₁Q)) hRn hx
    · rw [Set.mem_singleton_iff.1 hx]
      obtain ⟨hi, hρi⟩ := exists_inv_mem_and_map_inv_of_ne_zero hker hg'0
      obtain ⟨_, h'⟩ := mem_comap.1 (hR₁Q hgU.2.2)
      rw [← hρi]; exact h'
  have hRw : R ∈ spec (away (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (imagePoint ξ ρ A)) (ρ ⟨g, hgξ⟩)) := hb.mid hRC hCw hwR
  rw [hspec] at hRw
  exact ⟨hAξ, hRw.1⟩

theorem mem_or_inv_mem_preimageSubalgebra (hker : ∀ x : ξ, ρ x = 0 ↔ ¬ IsUnitIn ξ (x : L)) (hξ : ∀ x : L, x ∈ ξ ∨ x⁻¹ ∈ ξ)
    {V : Subalgebra Λ M} (hV : ∀ x : M, x ∈ V ∨ x⁻¹ ∈ V) : ∀ x : L, x ∈ preimageSubalgebra ρ V ∨ x⁻¹ ∈ preimageSubalgebra ρ V := by
  intro x
  by_cases hx : x ∈ ξ
  · by_cases h0 : ρ ⟨x, hx⟩ = 0
    · exact Or.inl (mem_comap.2 ⟨hx, by rw [h0]; exact V.zero_mem⟩)
    · obtain ⟨hi, hρi⟩ := exists_inv_mem_and_map_inv_of_ne_zero hker h0
      rcases hV (ρ ⟨x, hx⟩) with h | h
      · exact Or.inl (mem_comap.2 ⟨hx, h⟩)
      · exact Or.inr (mem_comap.2 ⟨hi, by rw [hρi]; exact h⟩)
  · have hi : x⁻¹ ∈ ξ := (hξ x).resolve_left hx
    refine Or.inr (mem_comap.2 ⟨hi, ?_⟩)
    have h0 : ρ ⟨x⁻¹, hi⟩ = 0 := by
      rw [hker]
      rintro ⟨-, -, h⟩
      rw [inv_inv] at h
      exact hx h
    rw [h0]; exact V.zero_mem

theorem dominates_preimageSubalgebra (hker : ∀ x : ξ, ρ x = 0 ↔ ¬ IsUnitIn ξ (x : L)) {S V : Subalgebra Λ M} (h : Dominates V S) :
    Dominates (preimageSubalgebra ρ V) (preimageSubalgebra ρ S) := by
  refine ⟨fun x hx => ?_, fun x ⟨hx, hnu⟩ => ⟨?_, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := mem_comap.1 hx; exact mem_comap.2 ⟨h1, h.1 h2⟩
  · obtain ⟨h1, h2⟩ := mem_comap.1 hx; exact mem_comap.2 ⟨h1, h.1 h2⟩
  · rintro ⟨hxV, hx0, hxi⟩
    obtain ⟨h1, h2⟩ := mem_comap.1 hx
    obtain ⟨hi1, hi2⟩ := mem_comap.1 hxi
    have hU : IsUnitIn ξ x := ⟨h1, hx0, hi1⟩
    have hρ0 : ρ ⟨x, h1⟩ ≠ 0 := fun h0 => (hker _).1 h0 hU
    obtain ⟨hi', hρi⟩ := exists_inv_mem_and_map_inv_of_ne_zero hker hρ0
    have hinvV : (ρ ⟨x, h1⟩)⁻¹ ∈ V := by rw [← hρi]; exact hi2
    by_cases hS : IsUnitIn S (ρ ⟨x, h1⟩)
    · exact hnu ⟨hx, hx0, mem_comap.2 ⟨hi', by rw [hρi]; exact hS.2.2⟩⟩
    · exact (h.2 ⟨h2, hS⟩).2 ⟨h.1 h2, hρ0, hinvV⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HypersurfaceFrameExistence
