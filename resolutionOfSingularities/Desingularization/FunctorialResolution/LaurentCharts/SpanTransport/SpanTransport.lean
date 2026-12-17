import Mathlib
namespace Desingularization.FunctorialResolution.LaurentCharts.SpanTransport.SpanTransport
universe u

section

open scoped Pointwise

variable {k : Type u} [Field k]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanTransport.map_products_mem_span {L L' : Type u} [CommRing L] [CommRing L'] [Algebra k L'] (Ŷ : Subalgebra k L')
    (Λ₁ Λ₂ : L →+* L') (M M' : Set L) (h : ∀ x ∈ M, Λ₁ x ∈ Submodule.span Ŷ (Λ₂ '' M')) :
    ∀ z ∈ Set.image2 (· * ·) M M, Λ₁ z ∈ Submodule.span Ŷ (Λ₂ '' Set.image2 (· * ·) M' M') := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  rw [map_mul]
  have hprod := Submodule.mul_mem_mul (h x hx) (h y hy)
  rw [Submodule.span_mul_span] at hprod
  have himg : Λ₂ '' Set.image2 (· * ·) M' M' = Λ₂ '' M' * Λ₂ '' M' := by
    rw [← Set.image2_mul, Set.image_image2_distrib (map_mul Λ₂), Set.image2_mul]
  rw [himg]
  exact hprod

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanTransport.map_mem_span_image {L L' : Type u} [CommRing L] [CommRing L'] [Algebra k L] [Algebra k L'] (R₀ : Subalgebra k L)
    (Ŷ : Subalgebra k L') (Λ : L →+* L') (hΛ : ∀ x ∈ R₀, Λ x ∈ Ŷ) (S : Set L) {z : L}
    (hz : z ∈ Submodule.span R₀ S) : Λ z ∈ Submodule.span Ŷ (Λ '' S) := by
  induction hz using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c y _ hy =>
    have e : Λ (c • y) = (⟨Λ c, hΛ c c.2⟩ : Ŷ) • Λ y := by
      show Λ ((c : L) * y) = Λ c * Λ y
      rw [map_mul]
    rw [e]
    exact Submodule.smul_mem _ _ hy

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanTransport.mem_span_of_subset_span {L' : Type u} [CommRing L'] [Algebra k L'] (Ŷ : Subalgebra k L') {S T : Set L'}
    (h : S ⊆ Submodule.span Ŷ T) {z : L'} (hz : z ∈ Submodule.span Ŷ S) : z ∈ Submodule.span Ŷ T :=
  (Submodule.span_le.mpr h) hz

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanTransport.image_subset_span_of_span_eq_products {L L' : Type u} [CommRing L] [CommRing L'] [Algebra k L] [Algebra k L'] (R₀ R₀' : Subalgebra k L)
    (Ŷ : Subalgebra k L') (Λ₁ Λ₂ : L →+* L') (h₁ : ∀ x ∈ R₀, Λ₁ x ∈ Ŷ) (h₂ : ∀ x ∈ R₀', Λ₂ x ∈ Ŷ)
    (M M' Gn Gn' : Set L) (hGn : Submodule.span R₀ Gn = Submodule.span R₀ (Set.image2 (· * ·) M M))
    (hGn' : Submodule.span R₀' Gn' = Submodule.span R₀' (Set.image2 (· * ·) M' M'))
    (hT : ∀ x ∈ M, Λ₁ x ∈ Submodule.span Ŷ (Λ₂ '' M')) :
    Λ₁ '' Gn ⊆ Submodule.span Ŷ (Λ₂ '' Gn') := by
  rintro _ ⟨g, hg, rfl⟩
  have hg' : g ∈ Submodule.span R₀ (Set.image2 (· * ·) M M) := hGn ▸ Submodule.subset_span hg
  have hpush := _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanTransport.map_mem_span_image R₀ Ŷ Λ₁ h₁ _ hg'
  refine _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanTransport.mem_span_of_subset_span Ŷ ?_ hpush
  rintro _ ⟨z, hz, rfl⟩
  refine _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanTransport.mem_span_of_subset_span Ŷ ?_ (_root_.Desingularization.FunctorialResolution.LaurentCharts.SpanTransport.map_products_mem_span Ŷ Λ₁ Λ₂ M M' hT z hz)
  rintro _ ⟨w, hw, rfl⟩
  have hw' : w ∈ Submodule.span R₀' Gn' := hGn' ▸ Submodule.subset_span hw
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanTransport.map_mem_span_image R₀' Ŷ Λ₂ h₂ _ hw'

end

end Desingularization.FunctorialResolution.LaurentCharts.SpanTransport.SpanTransport
