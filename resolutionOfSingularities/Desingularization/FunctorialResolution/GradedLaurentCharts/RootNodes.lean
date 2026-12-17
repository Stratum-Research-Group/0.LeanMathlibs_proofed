import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupChains.RootChain
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.RootNodes
open AlgebraicGeometry CategoryTheory

universe u

section

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.exist_root_chart_nodes (CI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ColumnIdealFamily.{u}) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ExistRootChartNodes CI := by
  intro k _ _ p _ _ s j R W hW _ w 𝔞 hWD
  obtain ⟨n, mc, gens, par, r, cidx, Rg, sz, zG, cπ, nπ, τ, hC, h16⟩ := hWD
  dsimp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.GradedChartSkeletonAt] at hC
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h17, h18, h19, h20,
    h21, h22⟩ := hC
  refine ⟨n, mc, gens, par, r, cidx,
    fun i => ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain _ gens par n i, Rg i, sz, zG i, cπ i, nπ i, τ i, fun _ => ∅⟩, ?_, ?_⟩
  · unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsAdmissibleChainPrefix
    dsimp only
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
      fun Y hY hYd y hg b₁ b₂ e₁ e₂ φ₁ φ₂ f₁ f₂ => h15 Y hY hYd y hg b₁ b₂ e₁ e₂ φ₁ φ₂ f₁ f₂⟩
  · intro i hi i' hi'
    refine ⟨rfl, rfl, ?_, ?_, ?_⟩
    · refine ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupChains.chain_principal_last 𝔞 gens par mc n h3 h6 h12 i hi, (h16 i hi).1,
        (h16 i hi).2, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupChains.hasFullConstantField_of_degreeZeroPart (h16 i hi).1,
        fun _ _ _ hx => absurd hx (Set.notMem_empty _), ?_, ?_, ?_, h19 i hi, h20 i hi⟩
      · exact (h17 i hi).elim fun hm hQ => ⟨⟨_, hm⟩, rfl, hQ⟩
      · intro D Q _ hQ
        rw [if_pos (Finset.mem_univ D)]
        rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.constantContraction, Ideal.span_le]
        exact h18 i hi D Q hQ
      · intro D hD
        exact absurd (Finset.mem_univ D) hD
    · have h' := (h21 i' hi' i hi).1
      have hO := h21 i hi i' hi'
      refine ⟨hO.1, ?_, hO.2.1, rfl, fun l hl _ => hO.2.2.1 ⟨l, hl⟩, fun _ => rfl, hO.2.2.2⟩
      exact h'.elim fun c hc => hc.elim fun m hm =>
        ⟨c, m, hm.1, hm.2.1, (congrArg (Algebra.adjoin k) (Set.union_comm _ _)).trans hm.2.2⟩
    · intro Y hY hYd y hg b₁ b₂ e₁ e₂ φ₁ φ₂ f₁ f₂
      have hc := h22 Y hY hYd y hg b₁ b₂ e₁ e₂ φ₁ φ₂ f₁ f₂ i hi i' hi'
      exact hc.elim fun a ha => ⟨a, ha.1, ha.2.elim fun c hc' => hc'.elim fun m hm =>
        ⟨⟨c, m, hm.1, hm.2.1, hm.2.2.1⟩, hm.2.2.2.1, hm.2.2.2.2.1, rfl,
          fun l hl _ => hm.2.2.2.2.2.1 ⟨l, hl⟩,
          fun _ => by simp only [Set.image_empty], hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1,
          hm.2.2.2.2.2.2.2.2⟩⟩

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.RootNodes
