import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.NormalAdjoin
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

theorem descent_semistableModel {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    {w : Valuation Ω ℝ≥0} (hD : ValuationCharts.DescentToStandardChart k Ω w) (hN : ValuationCharts.IsNormalChart k Ω w)
    (hR : IsRefinement k Ω w) : Descends k Ω w := by
  intro l K K' S T D f τ c C' Ψ hK hT hKK' hDK hDC' hDen hf hτ hfc hC'A hmono hhasse hΨ
  have hlK : l ≤ K := hK ▸ le_sup_left
  have hTK : T ∈ K := hK ▸ (le_sup_right : k⟮T⟯ ≤ l ⊔ k⟮T⟯) (mem_adjoin_simple_self k T)
  have hAK : ∀ a ∈ S.R ⊔ Algebra.adjoin (valuationRing k w) {T}, a ∈ K := by
    have hle : S.R ⊔ Algebra.adjoin (valuationRing k w) {T} ≤ (K.toSubalgebra.restrictScalars (valuationRing k w)) :=
      sup_le (fun x hx => hlK (S.mem_field hx)) (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hTK))
    exact fun a ha => hle ha
  have hEss : ValuationCharts.IsEssentiallyFiniteType w (S.R ⊔ Algebra.adjoin (valuationRing k w) {T}) := by
    obtain ⟨B, ⟨hBfg, -, -⟩, hRB⟩ := S.aff
    have hRB' : S.R = center w B := SetLike.coe_injective (hRB.trans (coe_center B).symm)
    refine ⟨B ⊔ Algebra.adjoin (valuationRing k w) {T}, hBfg.sup ⟨{T}, by simp⟩,
      sup_le_sup_right ((le_center B).trans hRB'.symm.le) _, sup_le ?_ (le_sup_right.trans (le_center _))⟩
    rw [hRB']
    exact center_mono le_sup_left
  have hnorm : ∀ g ∈ K, IsIntegral (S.R ⊔ Algebra.adjoin (valuationRing k w) {T} : Subalgebra (valuationRing k w) Ω) g →
      C'.HasDenominatorsIn (S.R ⊔ Algebra.adjoin (valuationRing k w) {T}) g := by
    intro g hg hi
    rw [hK] at hg
    exact MonomialChart.HasDenominatorsIn.of_mem (CoefficientDescent.normal_adjoin l S.R (fun x hx => S.mem_field hx) (hN l S) T hT g hg hi)
  obtain ⟨C0, Z, hout⟩ := hD K K' _ f τ c hKK' hAK hEss hf hτ hfc C' hC'A hmono hhasse (Or.inr hnorm)
  obtain ⟨hC0A, htr, -, -, -, hβ, -⟩ := hout
  have hDC0 : D ≤ C0.R := fun x hx => ((htr x (hDK x hx)).1).2 (hDC' hx)
  have hDen0 : ∀ g ∈ S.R ⊔ Algebra.adjoin (valuationRing k w) {T}, C0.HasDenominatorsIn D g := by
    intro g hg
    obtain ⟨b, hb, hbm, hgb⟩ := hDen g hg
    exact ⟨b, hb, ((htr b (hDK b hb)).2.1).2 hbm, hgb⟩
  have hC0D : C0.HasDenominatorsOver D := ⟨hDC0, fun g hg => MonomialChart.HasDenominatorsIn.trans hDen0 (hC0A.2 g hg)⟩
  obtain ⟨C, hRC, hSees, hMono, hFull, -, hDenO, -⟩ :=
    hR K C0 Ψ (fun a ha => ((htr a (hΨ a ha).1).2.1).2 (hΨ a ha).2) 0 zero_lt_one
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

end Desingularization.SemistableReduction.RegularModels.ChartExpansion
