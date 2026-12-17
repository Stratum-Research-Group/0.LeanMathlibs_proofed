import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartRefinementMonomial
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.HenselizationDescentProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ValuedFieldPropositions
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω]

namespace ChartRefinement

theorem isRefinedBy_of_isMonomial {K : IntermediateField k Ω} (C₁ C : ValuationChart w K) {B₁ A : Subalgebra (groundValuationRing k w) Ω}
    (t : Finset Ω)
    (hR₁ : C₁.R = localizationAtCenterSubalgebra w B₁) (hA : A = B₁ ⊔ Algebra.adjoin (groundValuationRing k w) (t : Set Ω)) (hCA : C.HasMonomialDenominatorsOver A)
    (hfr : ∀ g ∈ t, ∃ a ∈ B₁, ∃ b ∈ B₁, (b ≠ 0 → C.IsMonomial b) ∧ g = a / b)
    (hx : ∀ i, C.IsMonomial (C₁.x i)) : C₁.IsRefinedBy C := by
  have hB₁R : B₁ ≤ C₁.R := hR₁ ▸ le_centerSubalgebra B₁
  have hB₁C : B₁ ≤ C.R :=
    (hA ▸ (le_sup_left : B₁ ≤ B₁ ⊔ Algebra.adjoin (groundValuationRing k w) (t : Set Ω))).trans hCA.1
  have h1 : C₁.R ≤ C.R := by
    rw [hR₁, ← C.centerSubalgebra_ring]; exact centerSubalgebra_mono hB₁C
  obtain ⟨D, hD0, hD⟩ := C.exists_subalgebra_mem_iff_hasMonomialDenominator C₁.R
  have hAD : A ≤ D := by
    rw [hA]
    refine sup_le (fun g hg => hD0 (hB₁R hg)) (Algebra.adjoin_le fun g hg => (hD g).2 ?_)
    obtain ⟨a, ha, b, hb, hbm, rfl⟩ := hfr g hg
    by_cases hb0 : b = 0
    · rw [hb0, div_zero]; exact ValuationChart.HasMonomialDenominator.of_mem C₁.R.zero_mem
    · exact ValuationChart.HasMonomialDenominator.div (ValuationChart.HasMonomialDenominator.of_mem (hB₁R ha)) (ValuationChart.HasMonomialDenominator.of_mem (hB₁R hb)) (hbm hb0)
  exact ⟨ValuationChart.HasMonomialDenominatorsOver.of_hasMonomialDenominator hCA h1 fun g hg => (hD g).1 (hAD hg), hx⟩

end ChartRefinement
open Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.ChartRefinement

theorem localUniformizationOneRingDirected_of_existsToricRefinement (_hw : HenselianValuations.IsAdmissibleBase k Ω w) (hT : ExistsToricRefinement k Ω w) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.LocalUniformizationOneRingDirected k Ω w := by
  classical
  intro K
  refine ⟨fun A₀ hA₀ H => ?_, fun hE C₁ C₂ => ?_⟩
  · intro A hA Ψ hΨ
    obtain ⟨t₀, ht₀⟩ := hA₀.1
    obtain ⟨t, ht⟩ := hA.1
    have hAK : A ≤ K.toSubalgebra.restrictScalars (groundValuationRing k w) := hA.le_restrictScalars
    have hfr : ∀ g ∈ t₀, ∃ a ∈ A, ∃ b ∈ A, g = a / b := fun g hg =>
      (hA.2.2 g).1 (hA₀.le_restrictScalars (ht₀ ▸ Algebra.subset_adjoin hg))
    choose! fa hfa fb hfb hg using hfr
    set Ψ' : Finset Ω := (Ψ ∪ t₀.image fb ∪ t).filter (· ≠ 0) with hΨ'def
    have hΨ' : ∀ ψ ∈ Ψ', ψ ∈ K ∧ ψ ≠ 0 := by
      intro ψ hψ
      rw [hΨ'def, Finset.mem_filter, Finset.mem_union, Finset.mem_union, Finset.mem_image] at hψ
      refine ⟨?_, hψ.2⟩
      rcases hψ.1 with (h | ⟨g, hg, rfl⟩) | h
      · exact (hΨ ψ h).1
      · exact hAK (hfb g hg)
      · exact hAK (ht ▸ Algebra.subset_adjoin h)
    have hmem : ∀ ψ, ψ ≠ 0 → (ψ ∈ Ψ ∨ (∃ g ∈ t₀, fb g = ψ) ∨ ψ ∈ t) → ψ ∈ Ψ' := by
      intro ψ h0 h
      rw [hΨ'def, Finset.mem_filter, Finset.mem_union, Finset.mem_union, Finset.mem_image]
      refine ⟨?_, h0⟩
      rcases h with h | h | h
      exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr h]
    obtain ⟨C, hCA₀, hCm⟩ := H Ψ' hΨ'
    obtain ⟨C', hLE, hS, -⟩ := hT K C Ψ' hCm 0 zero_lt_one
    refine ⟨C', ?_, fun ψ hψ => hS ψ (hmem ψ (hΨ ψ hψ).2 (Or.inl hψ))⟩
    have hAR : A ≤ C'.R := by
      rw [← ht]
      refine Algebra.adjoin_le fun g hg => ?_
      by_cases h0 : g = 0
      · rw [h0]; exact C'.R.zero_mem
      · exact (hS g (hmem g h0 (Or.inr (Or.inr hg)))).2.1
          (hA.2.1 g (ht ▸ Algebra.subset_adjoin hg))
    obtain ⟨D, hD0, hD⟩ := C'.exists_subalgebra_mem_iff_hasMonomialDenominator A
    have hA₀D : A₀ ≤ D := by
      rw [← ht₀]
      refine Algebra.adjoin_le fun g hg' => (hD g).2 ?_
      rw [hg g hg']
      by_cases hb0 : fb g = 0
      · rw [hb0, div_zero]; exact ValuationChart.HasMonomialDenominator.of_mem A.zero_mem
      · exact ValuationChart.HasMonomialDenominator.div (ValuationChart.HasMonomialDenominator.of_mem (hfa g hg')) (ValuationChart.HasMonomialDenominator.of_mem (hfb g hg'))
          (hS _ (hmem _ hb0 (Or.inr (Or.inl ⟨g, hg', rfl⟩)))).1
    exact ValuationChart.HasMonomialDenominatorsOver.of_hasMonomialDenominator (hCA₀.trans_isRefinedBy hLE) hAR fun g hg => (hD g).1 (hA₀D hg)
  · obtain ⟨B₁, hB₁, hR₁⟩ := C₁.exists_isAffineModel_eq_centerSubalgebra
    obtain ⟨B₂, hB₂, hR₂⟩ := C₂.exists_isAffineModel_eq_centerSubalgebra
    obtain ⟨t₁, ht₁⟩ := hB₁.1
    obtain ⟨t₂, ht₂⟩ := hB₂.1
    have hAK : B₁ ⊔ B₂ ≤ K.toSubalgebra.restrictScalars (groundValuationRing k w) := sup_le hB₁.le_restrictScalars hB₂.le_restrictScalars
    have hA : IsAffineModel w K (B₁ ⊔ B₂) := by
      refine ⟨hB₁.1.sup hB₂.1, fun f hf => (sup_le (c := ValuationLeOneSubalgebra.valuationLeOneSubalgebra (k := k) (w := w))
         (fun g hg => hB₁.2.1 g hg)
        (fun g hg => hB₂.2.1 g hg)) hf, fun f => ⟨fun hf => ?_, ?_⟩⟩
      · obtain ⟨g, hg, h, hh, rfl⟩ := (hB₁.2.2 f).1 hf
        exact ⟨g, (le_sup_left : B₁ ≤ _) hg, h, (le_sup_left : B₁ ≤ _) hh, rfl⟩
      · rintro ⟨g, hg, h, hh, rfl⟩
        exact div_mem (hAK hg : g ∈ K) (hAK hh : h ∈ K)
    have f₁ : ∀ g ∈ t₂, ∃ a ∈ B₁, ∃ b ∈ B₁, g = a / b := fun g hg =>
      (hB₁.2.2 g).1 (hB₂.le_restrictScalars (ht₂ ▸ Algebra.subset_adjoin hg))
    have f₂ : ∀ g ∈ t₁, ∃ a ∈ B₂, ∃ b ∈ B₂, g = a / b := fun g hg =>
      (hB₂.2.2 g).1 (hB₁.le_restrictScalars (ht₁ ▸ Algebra.subset_adjoin hg))
    choose! a₁ ha₁ b₁ hb₁ he₁ using f₁
    choose! a₂ ha₂ b₂ hb₂ he₂ using f₂
    set Ψ : Finset Ω := (Finset.univ.image C₁.x ∪ Finset.univ.image C₂.x ∪ t₂.image b₁ ∪
      t₁.image b₂).filter (· ≠ 0) with hΨdef
    have hmem : ∀ ψ, ψ ≠ 0 → ((∃ i, C₁.x i = ψ) ∨ (∃ i, C₂.x i = ψ) ∨ (∃ g ∈ t₂, b₁ g = ψ) ∨
        (∃ g ∈ t₁, b₂ g = ψ)) → ψ ∈ Ψ := by
      intro ψ h0 h
      simp only [hΨdef, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and]
      refine ⟨?_, h0⟩
      rcases h with h | h | h | h
      exacts [Or.inl (Or.inl (Or.inl h)), Or.inl (Or.inl (Or.inr h)), Or.inl (Or.inr h), Or.inr h]
    have hΨ : ∀ ψ ∈ Ψ, ψ ∈ K ∧ ψ ≠ 0 := by
      intro ψ hψ
      simp only [hΨdef, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and] at hψ
      refine ⟨?_, hψ.2⟩
      rcases hψ.1 with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨g, hg, rfl⟩) | ⟨g, hg, rfl⟩
      · exact C₁.mem_field_of_mem_ring (C₁.x_mem i).1
      · exact C₂.mem_field_of_mem_ring (C₂.x_mem i).1
      · exact hB₁.le_restrictScalars (hb₁ g hg)
      · exact hB₂.le_restrictScalars (hb₂ g hg)
    obtain ⟨C, hCA, hCS⟩ := hE (B₁ ⊔ B₂) hA Ψ hΨ
    refine ⟨C, isRefinedBy_of_isMonomial C₁ C t₂ hR₁ (by rw [ht₂]) hCA (fun g hg => ⟨a₁ g, ha₁ g hg, b₁ g, hb₁ g hg,
        fun h0 => (hCS _ (hmem _ h0 (Or.inr (Or.inr (Or.inl ⟨g, hg, rfl⟩))))).1, he₁ g hg⟩)
        (fun i => (hCS _ (hmem _ (C₁.boundaryCoord_ne_zero i) (Or.inl ⟨i, rfl⟩))).1),
      isRefinedBy_of_isMonomial C₂ C t₁ hR₂ (by rw [ht₁, sup_comm]) hCA (fun g hg => ⟨a₂ g, ha₂ g hg, b₂ g, hb₂ g hg,
        fun h0 => (hCS _ (hmem _ h0 (Or.inr (Or.inr (Or.inr ⟨g, hg, rfl⟩))))).1, he₂ g hg⟩)
        (fun i => (hCS _ (hmem _ (C₂.boundaryCoord_ne_zero i) (Or.inr (Or.inl ⟨i, rfl⟩)))).1)⟩

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
