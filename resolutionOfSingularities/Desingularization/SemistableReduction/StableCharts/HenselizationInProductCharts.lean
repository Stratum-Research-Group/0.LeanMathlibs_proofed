import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.LocalMonomializationOfAdjoinedTuple
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts
namespace AdjoinTupleMonomialization
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem normValuation_le_one_of_norm_le_one {x : Ω} (h : ‖x‖ ≤ 1) : normValuation Ω x ≤ 1 := by
  show ‖x‖₊ ≤ 1
  rw [← NNReal.coe_le_coe]; simpa using h

end AdjoinTupleMonomialization

variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem henselizationInProductCharts_of_isAlgClosed [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.PerfectBaseField k] : HenselizationInProductCharts k Ω := by
  classical
  intro K hV hE N b hG z hz hz1 C
  have hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := fun c hc => hV.2.1 c hc
  obtain ⟨hEF, hFft⟩ := AdjoinTupleMonomialization.hasLocalMonomialization_adjoinTuple_and_essFiniteType hw hE C hG
  obtain ⟨A, G, θ₀, θ, hAfg, hAF, hA1, hHR, -, hGmin, hs⟩ :=
    ImmediateExtensions.HenselizationPropositions.existsHenselianRootGenerator hw (adjoinTuple K b) {z} (by simpa using hz)
  have hzθ : z ∈ adjoinTuple K b ⊔ k⟮θ⟯ := hs z (Finset.mem_singleton_self z)
  obtain ⟨t, ht⟩ := hAfg
  have htA : ∀ x ∈ t, x ∈ A := fun x hx => ht ▸ Algebra.subset_adjoin hx
  obtain ⟨A₁, hA₁, htA₁⟩ := exists_isAffineModel_forall_mem hw (adjoinTuple K b) hFft t
    (fun x hx => ⟨hAF (htA x hx), hA1 _ (htA x hx)⟩)
  have hAA₁ : A ≤ A₁ := by rw [← ht]; exact Algebra.adjoin_le (fun x hx => htA₁ x hx)
  have hHR₁ : IsHenselianRoot (normValuation Ω) A₁ G θ₀ θ := hHR.mono hAA₁
  have hθ1 : normValuation Ω θ ≤ 1 := hHR₁.valuation_le_one hA₁.2.1
  have hA'' : IsAffineModel (normValuation Ω) (adjoinTuple K b ⊔ k⟮θ⟯) (A₁ ⊔ Algebra.adjoin k {θ}) := by
    simpa using hA₁.sup_adjoin hw {θ} (by simpa using hθ1)
  have hEθ : HasLocalMonomialization (normValuation Ω) (adjoinTuple K b ⊔ k⟮θ⟯) :=
    TrivialOnBase.localUniformizationOfAdjoinHenselRoot_of_isTrivialOnBase hw (adjoinTuple K b) A G θ₀ θ hFft hAF hA1 hHR hEF
  have hEvalMemAdjoin : G.eval θ₀ ∈ adjoinTuple K b :=
    eval_mem (R := (adjoinTuple K b).toSubalgebra) (fun i => hAF (hHR.2.1 i)) (hAF hHR.2.2.1)
  have hGlt : normValuation Ω (G.eval θ₀) < 1 := by
    have h1 := valuation_eval_sub_le (w := normValuation Ω) (P := G) (fun i => hA1 _ (hHR.2.1 i)) (hA1 _ hHR.2.2.1)
      (hHR.valuation_le_one hA1)
    rw [hHR.2.2.2.1, sub_zero, Valuation.map_sub_swap] at h1
    exact lt_of_le_of_lt h1 hHR.2.2.2.2.2
  set Ψ : Finset Ω := ({z, G.eval θ₀} : Finset Ω).filter (· ≠ 0) with hΨdef
  have hΨ : ∀ ψ ∈ Ψ, ψ ∈ adjoinTuple K b ⊔ k⟮θ⟯ ∧ ψ ≠ 0 := by
    intro ψ hψ
    rw [hΨdef, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hψ
    refine ⟨?_, hψ.2⟩
    rcases hψ.1 with rfl | rfl
    · exact hzθ
    · exact (le_sup_left : adjoinTuple K b ≤ _) hEvalMemAdjoin
  obtain ⟨C'', hC''den, hC''sees⟩ := hEθ _ hA'' Ψ hΨ
  have hzR : z ∈ C''.R := by
    by_cases h0 : z = 0
    · rw [h0]; exact zero_mem _
    · exact (hC''sees z (by simp [hΨdef, h0])).2.1 (AdjoinTupleMonomialization.normValuation_le_one_of_norm_le_one hz1)
  have hIF : C''.IsMultipleOfFullMonomial (G.eval θ₀) := by
    by_cases h0 : G.eval θ₀ = 0
    · rw [h0]; exact C''.isMultipleOfFullMonomial_zero
    · exact (hC''sees _ (by simp [hΨdef, h0])).2.2 hGlt
  have hdeg : G.natDegree ≤ (minpoly (adjoinTuple K b) θ).natDegree := by
    rw [hGmin, Polynomial.natDegree_map]
  obtain ⟨C₃, hC₃⟩ := TrivialOnBase.descendChartOfMinDegree_of_isTrivialOnBase hw (adjoinTuple K b) (adjoinTuple K b ⊔ k⟮θ⟯) A₁ G θ₀ θ le_sup_left
    hA₁.le_toSubalgebra hHR₁ hdeg C'' hC''den hIF
  have hz₃ : z ∈ localHenselization (normValuation Ω) C₃.R :=
    PrimitiveHenselianRoot.centerSubalgebra_sup_adjoin_subset_localHenselization (hHR₁.mono hC₃.1.1) (by rw [← hC₃.2.2.2.2]; exact hzR)
  obtain ⟨B₃, hB₃, hR₃⟩ := C₃.exists_isAffineModel_localRing_eq
  obtain ⟨t₃, ht₃⟩ := hB₃.1
  have ht₃B : ∀ x ∈ t₃, x ∈ B₃ := fun x hx => ht₃ ▸ Algebra.subset_adjoin hx
  obtain ⟨C₀, hCC₀, h₀⟩ := AdjoinChartSubalgebras.exists_isDominatedBy_eq_unit_mul_laurentMonomial hw hG hE C (t₃.filter (· ≠ 0)) (fun ψ hψ => by
    rw [Finset.mem_filter] at hψ
    exact ⟨hB₃.le_toSubalgebra (ht₃B ψ hψ.1), hψ.2⟩)
  have hB₃₀ : B₃ ≤ productChartRing C₀ b := by
    rw [← ht₃]
    refine Algebra.adjoin_le (fun x hx => ?_)
    by_cases h0 : x = 0
    · rw [h0]; exact zero_mem _
    · exact (h₀ x (Finset.mem_filter.2 ⟨hx, h0⟩)).1 (hB₃.2.1 x (ht₃B x hx))
  have hC₃₀ : C₃.R ≤ productChartRing C₀ b := by rw [hR₃]; exact localizationAtCenterSubalgebra_le_of_le hB₃₀
  refine ⟨C₀, hCC₀, fun C' hC' => ?_⟩
  have hRa : productChartRing C₀ b ≤ productChartRing C' b := localizationAtCenterSubalgebra_mono (sup_le_sup_right hC'.1.1 _)
  exact PrimitiveHenselianRoot.localHenselization_mono hRa (PrimitiveHenselianRoot.localHenselization_mono hC₃₀ hz₃)

end Desingularization.SemistableReduction.FormalFlows
