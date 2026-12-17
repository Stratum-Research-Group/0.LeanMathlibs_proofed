import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.MonomialLocalUniformizationAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
namespace MonomialLocalUniformization
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem normValuation_le_one_of_norm_le_one {x : Ω} (h : ‖x‖ ≤ 1) : normValuation Ω x ≤ 1 := by
  show ‖x‖₊ ≤ 1
  rw [← NNReal.coe_le_coe]; simpa using h

end MonomialLocalUniformization

variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem memLocalHenselizationEventually_of_isAlgClosed [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] : MemLocalHenselizationEventually k Ω := by
  classical
  intro K hV hE N b hG z hz hz1 C
  have hw : ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω) := hV.2.1
  obtain ⟨hEF, hFft⟩ := MonomialLocalUniformization.hasMonomialLocalUniformization_adjoinParams hw hE C hG
  obtain ⟨A, G, θ₀, θ, hAfg, hAF, hA1, hHR, -, hGmin, hs⟩ :=
    HenselianValuations.HenselizationAndKrasner.henselizationGeneratedByHenselRoot (GroundFields.isAdmissibleBase hw) (adjoinParams K b) {z} (by simpa using hz)
  have hzθ : z ∈ adjoinParams K b ⊔ k⟮θ⟯ := hs z (Finset.mem_singleton_self z)
  obtain ⟨t, ht⟩ := hAfg
  have htA : ∀ x ∈ t, x ∈ A := fun x hx => ht ▸ Algebra.subset_adjoin hx
  obtain ⟨A₁, hA₁, htA₁⟩ := exists_isAffineModel (adjoinParams K b) hFft t
    (fun x hx => ⟨hAF (htA x hx), hA1 _ (htA x hx)⟩)
  have hAA₁ : A ≤ A₁ := by rw [← ht]; exact Algebra.adjoin_le (fun x hx => htA₁ x hx)
  have hHR₁ : IsHenselRoot (normValuation Ω) A₁ G θ₀ θ := hHR.mono hAA₁
  have hθ1 : normValuation Ω θ ≤ 1 := hHR₁.valuation_le_one hA₁.2.1
  have hA'' : IsAffineModel (normValuation Ω) (adjoinParams K b ⊔ k⟮θ⟯) (A₁ ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) {θ}) := by
    simpa using hA₁.sup_adjoin {θ} (by simpa using hθ1)
  have hEθ : HasMonomialLocalUniformization (normValuation Ω) (adjoinParams K b ⊔ k⟮θ⟯) := GroundFields.ascendsAlongHenselRootAdjoin_of_isGround hw (adjoinParams K b) A G θ₀ θ hFft hAF hA1 hHR hEF
  have hEvalMemAdjoin : G.eval θ₀ ∈ adjoinParams K b :=
    eval_mem_of_coeff_mem (R := (adjoinParams K b).toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))) (fun i => hAF (hHR.2.1 i)) (hAF hHR.2.2.1)
  have hGlt : normValuation Ω (G.eval θ₀) < 1 := by
    have h1 := valuation_eval_sub_le (w := normValuation Ω) (P := G) (fun i => hA1 _ (hHR.2.1 i)) (hA1 _ hHR.2.2.1)
      (hHR.valuation_le_one hA1)
    rw [hHR.2.2.2.1, sub_zero, Valuation.map_sub_swap] at h1
    exact lt_of_le_of_lt h1 hHR.2.2.2.2.2
  set Ψ : Finset Ω := ({z, G.eval θ₀} : Finset Ω).filter (· ≠ 0) with hΨdef
  have hΨ : ∀ ψ ∈ Ψ, ψ ∈ adjoinParams K b ⊔ k⟮θ⟯ ∧ ψ ≠ 0 := by
    intro ψ hψ
    rw [hΨdef, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hψ
    refine ⟨?_, hψ.2⟩
    rcases hψ.1 with rfl | rfl
    · exact hzθ
    · exact (le_sup_left : adjoinParams K b ≤ _) hEvalMemAdjoin
  obtain ⟨C'', hC''den, hC''sees⟩ := hEθ _ hA'' Ψ hΨ
  have hzR : z ∈ C''.R := by
    by_cases h0 : z = 0
    · rw [h0]; exact zero_mem _
    · exact (hC''sees z (by simp [hΨdef, h0])).2.1 (MonomialLocalUniformization.normValuation_le_one_of_norm_le_one hz1)
  have hIF : C''.IsGroundMaximalIdealMultiple (G.eval θ₀) := by
    by_cases h0 : G.eval θ₀ = 0
    · rw [h0]; exact C''.isGroundMaximalIdealMultiple_zero
    · exact (hC''sees _ (by simp [hΨdef, h0])).2.2 hGlt
  have hdeg : G.natDegree ≤ (minpoly (adjoinParams K b) θ).natDegree := by
    rw [hGmin, Polynomial.natDegree_map]
  obtain ⟨C₃, hC₃⟩ := GroundFields.descentChartOfMinDegree hw (adjoinParams K b) (adjoinParams K b ⊔ k⟮θ⟯) A₁ G θ₀ θ le_sup_left hA₁.le_restrictScalars ⟨A₁, hA₁.1, le_rfl, le_centerSubalgebra A₁⟩ hHR₁ hdeg
    C'' hC''den hIF
  have hz₃ : z ∈ localHenselization (normValuation Ω) C₃.R :=
    PrimitiveHenselRoot.centerSubalgebra_sup_adjoin_subset_localHenselization (hHR₁.mono hC₃.1.1) (by rw [← hC₃.2.2.2.2.2.2]; exact hzR)
  obtain ⟨B₃, hB₃, hR₃⟩ := C₃.exists_isAffineModel_eq_centerSubalgebra
  obtain ⟨t₃, ht₃⟩ := hB₃.1
  have ht₃B : ∀ x ∈ t₃, x ∈ B₃ := fun x hx => ht₃ ▸ Algebra.subset_adjoin hx
  obtain ⟨C₀, hCC₀, h₀⟩ := AdjoinedChartRings.exists_isRefinedBy_monomial_form_chartRingAdjoin (GroundFields.isAdmissibleBase hw) hG hE C (t₃.filter (· ≠ 0)) (fun ψ hψ => by
    rw [Finset.mem_filter] at hψ
    exact ⟨hB₃.le_restrictScalars (ht₃B ψ hψ.1), hψ.2⟩)
  have hB₃₀ : B₃ ≤ productChartRing C₀ b := by
    rw [← ht₃]
    refine Algebra.adjoin_le (fun x hx => ?_)
    by_cases h0 : x = 0
    · rw [h0]; exact zero_mem _
    · exact (h₀ x (Finset.mem_filter.2 ⟨hx, h0⟩)).1 (hB₃.2.1 x (ht₃B x hx))
  have hC₃₀ : C₃.R ≤ productChartRing C₀ b := by rw [hR₃]; exact centerSubalgebra_le_centerSubalgebra hB₃₀
  refine ⟨C₀, hCC₀, fun C' hC' => ?_⟩
  have hRa : productChartRing C₀ b ≤ productChartRing C' b := centerSubalgebra_mono (sup_le_sup_right hC'.1.1 _)
  exact PrimitiveHenselRoot.localHenselization_mono hRa (PrimitiveHenselRoot.localHenselization_mono hC₃₀ hz₃)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
