import Desingularization.SemistableReduction.SameTranscendenceDegree.DescentAdjoin
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts
open Desingularization.SemistableReduction.LocalMonomialization

theorem descendChart_of_descendChartScaledRoot {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    {w : Valuation Ω ℝ≥0} (hD : Charts.DescendChartScaledRoot k Ω w) (hN : Charts.ChartsIntegrallyClosed k Ω w)
    (hR : ToricRefinement k Ω w) : DescendChart k Ω w := by
  intro l K K' S T D f τ c C' Ψ hK hT hKK' hDK hDC' hDen hf hτ hfc hC'A hmono hhasse hΨ
  have hSl : S.R ≤ l.toSubalgebra := fun x hx => S.mem_field_of_mem_localRing hx
  have hlK : l ≤ K := hK ▸ le_sup_left
  have hTK : T ∈ K := hK ▸ (le_sup_right : k⟮T⟯ ≤ l ⊔ k⟮T⟯) (mem_adjoin_simple_self k T)
  have hAK : S.R ⊔ Algebra.adjoin k {T} ≤ K.toSubalgebra :=
    sup_le (fun x hx => hlK (S.mem_field_of_mem_localRing hx)) (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hTK))
  have hnorm : ∀ g ∈ K, IsIntegral (S.R ⊔ Algebra.adjoin k {T} : Subalgebra k Ω) g →
      C'.HasMonomialDenominator (S.R ⊔ Algebra.adjoin k {T}) g := by
    intro g hg hi
    rw [hK] at hg
    exact MonomialChart.HasMonomialDenominator.of_mem (ChartDescent.mem_sup_adjoin_of_isIntegral_of_transcendental l S.R hSl (hN l S) T hT g hg hi)
  obtain ⟨C0, Z, hout⟩ := hD K K' _ f τ c hKK' hAK hf hτ hfc C' hC'A hmono hhasse (Or.inr hnorm)
  obtain ⟨hC0A, htr, -, hβ, -⟩ := hout
  have hDC0 : D ≤ C0.R := fun x hx => ((htr x (hDK hx)).1).2 (hDC' hx)
  have hDen0 : ∀ g ∈ S.R ⊔ Algebra.adjoin k {T}, C0.HasMonomialDenominator D g := by
    intro g hg
    obtain ⟨b, hb, hbm, hgb⟩ := hDen g hg
    exact ⟨b, hb, ((htr b (hDK hb)).2.1).2 hbm, hgb⟩
  have hC0D : C0.HasMonomialDenominatorsOver D := ⟨hDC0, fun g hg => MonomialChart.HasMonomialDenominator.trans hDen0 (hC0A.2 g hg)⟩
  obtain ⟨C, hRC, hSees, hMono, hFull, -, hDenO⟩ :=
    hR K C0 Ψ (fun a ha => ((htr a (hΨ a ha).1).2.1).2 (hΨ a ha).2)
  refine ⟨C, hDenO D hC0D, hSees, fun g hg => ⟨fun h => hRC (((htr g hg).1).2 h),
    fun h => hMono g (((htr g hg).2.1).2 h), fun h => hFull g (((htr g hg).2.2).2 h)⟩, ?_⟩
  intro g hg β hβm hgβ
  obtain ⟨β₀, hβ₀K, hβ₀m, hw, hββ₀⟩ := hβ β hβm
  refine ⟨β₀, hMono _ hβ₀m, hw, hRC ?_⟩
  have hmemK : g / β₀ ∈ K := div_mem hg hβ₀K
  refine ((htr _ hmemK).1).2 ?_
  have h0 : β ≠ 0 := hβm.ne_zero
  have h0' : β₀ ≠ 0 := hβ₀m.ne_zero
  have he : g / β₀ = g / β * (β / β₀) := by field_simp
  rw [he]
  exact mul_mem hgβ hββ₀

end Desingularization.SemistableReduction.GoodCharts
