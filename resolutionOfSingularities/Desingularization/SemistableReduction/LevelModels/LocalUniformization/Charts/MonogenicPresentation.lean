import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.CenterSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.StandardEtaleForm.LocalizationAtCenter
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.StandardEtaleForm.UnramifiedCenterIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.StandardEtaleForm.StandardEtalePresentation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartStandardPresentationProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ValuedFieldPropositions
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.LocalizationAtCenter

set_option maxHeartbeats 1600000 in
theorem existsMonogenicPresentation_of_isAdmissibleBase {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [IsAlgClosed Ω] (hw : HenselianValuations.IsAdmissibleBase k Ω w) : ExistsMonogenicPresentation k Ω w := by
  intro B hBfg hBle ι _ z s W hz hW _hres hmax hsep
  set A := B ⊔ Algebra.adjoin (groundValuationRing k w) (Set.range (Sum.elim z W)) with hAdef
  have hrange : Set.range (Sum.elim z W) ⊆ localizationAtCenterSubalgebra w B := by
    rintro _ ⟨j, rfl⟩
    cases j with
    | inl i => exact (hz i).1
    | inr l => exact hW l
  have hAB : A ≤ localizationAtCenterSubalgebra w B := sup_le (le_centerSubalgebra B) (Algebra.adjoin_le hrange)
  have hctr : localizationAtCenterSubalgebra w A = localizationAtCenterSubalgebra w B := le_antisymm (centerSubalgebra_le_centerSubalgebra hAB) (centerSubalgebra_mono le_sup_left)
  have hA : ∀ f ∈ A, w f ≤ 1 := fun f hf => valuation_le_one_of_mem_centerSubalgebra hBle f (hAB hf)
  have hctrO : ∀ f, f ∈ Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.LocalizationAtCenter.localizationAtCenter w A ↔ f ∈ localizationAtCenterSubalgebra w B := fun f => by rw [← hctr]; exact Iff.rfl
  have hmemA : ∀ j, Sum.elim z W j ∈ A := fun j =>
    (le_sup_right : Algebra.adjoin (groundValuationRing k w) _ ≤ A) (Algebra.subset_adjoin ⟨j, rfl⟩)
  let zA : ι ⊕ Fin s → A := fun j => ⟨Sum.elim z W j, hmemA j⟩
  let _ : Algebra (MvPolynomial (ι ⊕ Fin s) (groundValuationRing k w)) A :=
    (MvPolynomial.aeval zA).toRingHom.toAlgebra
  have : IsScalarTower (groundValuationRing k w) (MvPolynomial (ι ⊕ Fin s) (groundValuationRing k w)) A :=
    IsScalarTower.of_algebraMap_eq fun c => by
      rw [RingHom.algebraMap_toAlgebra, MvPolynomial.algebraMap_eq]
      simp
  have hAfg : A.FG := hBfg.sup ⟨(Set.finite_range (Sum.elim z W)).toFinset, by simp⟩
  have : Algebra.FiniteType (groundValuationRing k w) A := (Subalgebra.fg_iff_finiteType A).1 hAfg
  have : Algebra.FiniteType (MvPolynomial (ι ⊕ Fin s) (groundValuationRing k w)) A :=
    Algebra.FiniteType.of_restrictScalars_finiteType (groundValuationRing k w) _ A
  let ρ : MvPolynomial (ι ⊕ Fin s) (groundValuationRing k w) →+* Ω := (MvPolynomial.aeval (Sum.elim z W)).toRingHom
  have hρ : ∀ a, ((algebraMap (MvPolynomial (ι ⊕ Fin s) (groundValuationRing k w)) A a : A) : Ω) = ρ a := by
    intro a
    show A.val (MvPolynomial.aeval zA a) = MvPolynomial.aeval (Sum.elim z W) a
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl
  have hσ : ∀ P, ρ ((MvPolynomial.rename Sum.inr).toRingHom P) = MvPolynomial.aeval W P := by
    intro P
    show MvPolynomial.aeval (Sum.elim z W) (MvPolynomial.rename Sum.inr P) = _
    rw [MvPolynomial.aeval_rename, Sum.elim_comp_inr]
  have : Algebra.IsUnramifiedAt (MvPolynomial (ι ⊕ Fin s) (groundValuationRing k w)) (centerIdeal A hA) := by
    refine isUnramifiedAt_centerIdeal A hA ρ hρ W (MvPolynomial.rename Sum.inr).toRingHom hσ ?_ ?_
    · intro f hf
      exact hsep f ((hctrO f).1 hf)
    · intro f hf h1
      obtain ⟨ϖ, a₀, a, hϖ, ha₀, ha, he⟩ := hmax f ((hctrO f).1 hf) h1
      have hϖO : ϖ ∈ groundValuationRing k w := hϖ.le
      refine ⟨Option ι, inferInstance,
        fun o => o.elim (MvPolynomial.C ⟨ϖ, hϖO⟩) (fun i => MvPolynomial.X (Sum.inl i)),
        fun o => o.elim a₀ a, ?_, ?_, ?_⟩
      · rintro (_ | i)
        · show w (MvPolynomial.aeval (Sum.elim z W) (MvPolynomial.C _)) < 1
          rw [MvPolynomial.aeval_C]; exact hϖ
        · show w (MvPolynomial.aeval (Sum.elim z W) (MvPolynomial.X (Sum.inl i))) < 1
          rw [MvPolynomial.aeval_X]; exact (hz i).2
      · rintro (_ | i)
        · exact (hctrO a₀).2 ha₀
        · exact (hctrO (a i)).2 (ha i)
      · rw [Fintype.sum_option, he]
        show _ = a₀ * MvPolynomial.aeval (Sum.elim z W) (MvPolynomial.C (⟨ϖ, hϖO⟩ : groundValuationRing k w)) +
          ∑ i, a i * MvPolynomial.aeval (Sum.elim z W) (MvPolynomial.X (Sum.inl i))
        rw [MvPolynomial.aeval_C]
        simp only [MvPolynomial.aeval_X, Sum.elim_inl]
        rw [mul_comm a₀]
        rfl
  obtain ⟨θ, G, hGm, hG0, hG1, hθ, hAD⟩ := exists_standardEtale_presentation_of_isUnramifiedAt A hA ρ hρ
    (Algebra.adjoin (groundValuationRing k w) (Set.range (Sum.elim z W)))
    (fun a => by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨a, rfl⟩)
  refine ⟨θ, G, hGm, hG0, hG1, ?_⟩
  have hle : Algebra.adjoin (groundValuationRing k w) (Set.range (Sum.elim z W)) ⊔ Algebra.adjoin (groundValuationRing k w) {θ} ≤
      Algebra.adjoin (groundValuationRing k w) (insert θ (Set.range (Sum.elim z W))) :=
    sup_le (Algebra.adjoin_mono (Set.subset_insert _ _))
      (Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)))
  apply le_antisymm
  · rw [← hctr]
    exact centerSubalgebra_le_centerSubalgebra fun a ha => centerSubalgebra_mono hle (hAD a ha)
  · apply centerSubalgebra_le_centerSubalgebra
    rw [Algebra.adjoin_le_iff]
    rintro x (rfl | hx)
    · exact (hctrO _).1 hθ
    · exact hrange hx

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
