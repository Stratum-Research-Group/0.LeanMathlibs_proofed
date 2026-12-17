import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.WeightedCenterIdeal
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ConormalMinors
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.BlowupChartIntegralClosure
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.NormalizedClosureProperties
noncomputable section
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.LocalIdealGenerators
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.LocalIdealGenerators
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem preimageIdeal_isGeneratedOn_preimageChartIntegralClosure (hB : SpecLocalizationProperties vk) (hI : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureProperties vk K') (hRB : Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.NormalizedClosureProperties vk K K') {X : ModelSpace vk K} (hX : IsSeparatedVariety X)
    {ξ : Subalgebra vk.integer K} (hξ : ξ ∈ X) {ρ : ξ →ₐ[vk.integer] K'} (hρ : IsResidueMap ξ ρ) {π' a : IdealSheaf vk K'} {s d : ℕ}
    (hJ' : IsCoherentIdealSheaf (restrictedSpace X ρ) (idealMul (idealPow π' s) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal (idealPow a d)))) {O : Subalgebra vk.integer K} (hO : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart O)
    (hOX : spec O ⊆ X) (hOξ : O ≤ ξ) (φ₀ : ξ) (hφ₀ : ρ φ₀ ≠ 0) {S : Set K'}
    (hπ' : ∀ R' ∈ spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)), π' R' = span R' {ρ φ₀})
    (ha : ∀ R' ∈ spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)), a R' = span R' S) :
    IsGeneratedOn O (preimageIdeal X ρ (idealMul (idealPow π' s) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal (idealPow a d)))) (preimageChartIntegralClosure O ρ φ₀ S s d) := by
  have h := ((hRB X ξ ρ hX hξ hρ).2.2.2.2.2 _ hJ').2 O hO hOX hOξ
  have key : ∀ z ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O), (z ∈ sections (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) (idealMul (idealPow π' s) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal (idealPow a d))) ↔
      z / ρ φ₀ ^ s ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O))
        ((Submodule.span (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) S ^ d : Submodule (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) K') : Set K')) := by
    intro z hz
    have hu : ρ φ₀ ^ s ≠ 0 := pow_ne_zero _ hφ₀
    have loc : ∀ R' ∈ spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)),
        (z ∈ idealMul (idealPow π' s) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal (idealPow a d)) R' ↔ z / ρ φ₀ ^ s ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R' (S ^ d)) := by
      intro R' hR'
      have e2 : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal (idealPow a d) R' = span R' (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R' (S ^ d)) := by
        show Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R' (idealPow a d R') = _
        rw [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings.idealPow_eq_span_pow (ha R' hR') d, hI.span.2.1, hI.span.1]
      rw [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings.idealMul_eq_span_mul (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings.idealPow_eq_span_pow (hπ' R' hR') s) e2, Set.singleton_pow, mem_span_singleton_mul_iff hu, hI.span.1]
    rw [Submodule.span_pow]
    show _ ↔ z / ρ φ₀ ^ s ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) (span (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) (S ^ d))
    rw [hI.span.2.1]
    constructor
    · rintro ⟨-, hall⟩
      exact Desingularization.SemistableReduction.LevelIdeals.DilatationInBlowupChart.mem_integralClosureIdeal_of_forall_mem_spec hB hI fun R' hR' => (loc R' hR').1 (hall R' hR')
    · intro h
      exact ⟨hz, fun R' hR' => (loc R' hR').2 (Desingularization.SemistableReduction.LevelIdeals.DilatationInBlowupChart.mem_integralClosureIdeal_of_le hI (le_of_mem_spec hR') h)⟩
  convert h using 2
  ext f
  constructor
  · rintro ⟨hfO, hf⟩
    exact ⟨hfO, fun hξ' => (key _ (apply_mem_normalization_residueImage ρ hfO hξ')).2 (hf hξ')⟩
  · rintro ⟨hfO, hf⟩
    exact ⟨hfO, fun hξ' => (key _ (apply_mem_normalization_residueImage ρ hfO hξ')).1 (hf hξ')⟩

open Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.MinorIdealIsStable in
theorem minorsIdeal_isGeneratedOn_mulInvSpan_conormalMinors (hB : SpecLocalizationProperties vk) (hI : IdealSheafProperties vk) (hRB : Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.NormalizedClosureProperties vk K K') {X : ModelSpace vk K} (hX : IsSeparatedVariety X)
    {ξ : Subalgebra vk.integer K} (hξX : ξ ∈ X) {ρ : ξ →ₐ[vk.integer] K'} (hρ : IsResidueMap ξ ρ) {c : ℕ} {y : Fin c → K} (hy : IsMinimalGeneratingSystem ξ y)
    (hcl : IsCoherentIdealSheaf X (closureIdeal ξ)) {O : Subalgebra vk.integer K} (hO : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart O) (hOX : spec O ⊆ X) (hOξ : O ≤ ξ) :
    IsGeneratedOn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) (minorsIdeal X ρ y) (mulInvSpan (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) (conormalMinors ρ y (closureIdeal ξ O))) ∧
      ∃ x ∈ mulInvSpan (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) (conormalMinors ρ y (closureIdeal ξ O)), x ≠ 0 := by
  have hRBa := hRB X ξ ρ hX hξX hρ
  obtain ⟨hξO, hNch, hiff, -⟩ := hRBa.2.2.2.1 O hO hOX hOξ
  have hnoeth := exists_finite_span_eq_span_closureIdeal hI hcl hO hOX (fun R hR => (hB.spec_iff.1 hR).2.1) hξO
  refine ⟨⟨mulInvSpan_subset _ _, fun R' hR' => ?_⟩,
    exists_ne_zero_mem_mulInvSpan_conormalMinors hB hρ hy hOξ hnoeth (hB.spec_iff.1 hξO).2 (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.MinorIdealIsStable.le_normalize _) hNch.2.1⟩
  obtain ⟨-, R, hRO, hb⟩ := (hiff R').1 hR'
  have hR'l := hB.spec_iff.1 hR'
  have huniq := hRBa.2.1
  rw [Desingularization.SemistableReduction.LevelIdeals.FormSpace.minorsIdeal_eq_mulInvSpan_conormalMinors y hb (fun Q' hQ' => huniq R' Q' R hR'l.1 hQ' hb)]
  exact mulInvSpan_conormalMinors_eq_span_of_isLocalizationOf hB hρ hy hOξ hnoeth (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.MinorIdealIsStable.le_normalize _) (hB.spec_iff.1 hRO).2 hb.2.1 hR'l.2 hb.2.2.1
end
end Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.LocalIdealGenerators
