import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.HomogeneousChartOfNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.NormalVarietyAxiomInstances
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint.Normalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {Λ : Type u} [CommRing Λ] {L M : Type u} [Field L] [Algebra Λ L] [Field M] [Algebra Λ M]
  {ξ : Subalgebra Λ L} {ρ : ξ →ₐ[Λ] M}

theorem le_center_of_dominates {AY RY R₂ Q : Subalgebra Λ L} (hRY : RY ∈ spec AY) (hR₂ : R₂ ∈ spec AY) (hle : RY ≤ Q)
    (hd : Dominates Q R₂) : RY ≤ R₂ := by
  obtain ⟨p, -, rfl⟩ := hRY
  have hA2 : AY ≤ R₂ := RadiusTorsor.le_of_mem_spec hR₂
  apply Algebra.adjoin_le
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact hA2 hx
  · have hbL : (b : L) ∈ localizationAt AY p := Algebra.subset_adjoin (Or.inl b.2)
    have hbi : (b : L)⁻¹ ∈ localizationAt AY p := Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
    have hb0 : (b : L) ≠ 0 := by
      intro h0
      apply hb
      have : b = 0 := Subtype.ext h0
      rw [this]
      exact p.zero_mem
    have hUQ : IsUnitIn Q (b : L) := ⟨hle hbL, hb0, hle hbi⟩
    by_contra hc
    have hn : (b : L) ∈ nonUnitsIn R₂ := ⟨hA2 b.2, fun hU => hc hU.2.2⟩
    exact (hd.2 hn).2 hUQ

theorem pullbackAlong_eq_spanIn (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms Λ) (hv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalVarietyAxioms Λ) (hI : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.IdealSheafAxioms Λ) {X : PointSpace Λ L} (hX : IsNormalVariety X) {JJ : IdealSheaf Λ L}
    (hJ : IsCoherentIdeal X JJ) (hker : ∀ x : ξ, ρ x = 0 ↔ ¬ IsUnitIn ξ (x : L)) {A : Subalgebra Λ L} (hAX : spec A ⊆ X)
    (hAξ : A ≤ ξ) {S : Set L} (hS : IsGeneratedOn A JJ S) {R : Subalgebra Λ M} (hRl : IsLocalSubalgebra R)
    (hAR : imagePoint ξ ρ A ≤ R) :
    pullbackAlong X ξ ρ JJ R = spanIn R {z | ∃ y : ξ, (y : L) ∈ S ∧ z = ρ y} := by
  have hQl := isLocalRing_comap hker hRl
  have hAQ := le_comap_of_imagePoint_le hAξ hAR
  obtain ⟨R₁, ⟨hR₁A, hd₁⟩, -⟩ := hb.centre hQl hAQ
  have hR₁X := hAX hR₁A
  have hR₁Q : R₁ ≤ preimageSubalgebra ρ R := hd₁.1
  have hSξ : S ⊆ ξ := fun s hs => hAξ (hS.1 hs)
  apply Set.Subset.antisymm
  · intro z hz
    refine (Submodule.span_le.2 ?_) hz
    rintro _ ⟨x, RY, hRY, hRYξ, hxJ, hρ, rfl⟩
    have hRYQ : RY ≤ preimageSubalgebra ρ R := fun y hy => mem_comap.2 ⟨hRYξ hy, hρ ⟨y, hRYξ hy⟩ hy⟩
    obtain ⟨AY, -, hRYs, hAYX⟩ := hv.pt hX hRY
    obtain ⟨R₂, ⟨hR₂s, hd₂⟩, -⟩ := hb.centre hQl ((RadiusTorsor.le_of_mem_spec hRYs).trans hRYQ)
    have h12 : R₁ = R₂ := hv.dom_eq hX hR₁X (hAYX hR₂s) hQl hd₁ hd₂
    have hRY1 : RY ≤ R₁ := h12 ▸ le_center_of_dominates hRYs hR₂s hRYQ hd₂
    have hx1 : (x : L) ∈ JJ R₁ := by
      rw [hI.gen hX hJ hRY hR₁X hRY1]
      exact Submodule.subset_span hxJ
    rw [hS.2 R₁ hR₁A] at hx1
    obtain ⟨_, hm⟩ := map_mem_spanIn_image_of_mem_spanIn hR₁Q hSξ hx1
    exact hm
  · intro z hz
    refine (Submodule.span_le.2 ?_) hz
    rintro _ ⟨y, hy, rfl⟩
    refine Submodule.subset_span ⟨y, R₁, hR₁X, hR₁Q.trans comap_le, ?_, fun w hw => ?_, rfl⟩
    · rw [hS.2 R₁ hR₁A]
      exact Submodule.subset_span hy
    · obtain ⟨_, h⟩ := mem_comap.1 (hR₁Q hw)
      exact h

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint.Normalization
