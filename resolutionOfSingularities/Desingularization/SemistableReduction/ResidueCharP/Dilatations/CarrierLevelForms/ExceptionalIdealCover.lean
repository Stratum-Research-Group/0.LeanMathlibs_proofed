import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.PhiPrincipalCharts
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.GeneratedOnChart
open scoped NNReal

universe u
noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

section
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.LocalIdealGenerators
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem exists_unit_span_singleton_of_principal (hB : SpecLocalizationProperties vk) {W : ModelSpace vk K} {J : IdealSheaf vk K} {A R : Subalgebra vk.integer K} (hJ : IsCoherentIdealSheaf W J)
    (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) (hAW : spec A ⊆ W) (hR : R ∈ spec A) (hP : IsPrincipalAt J R) :
    ∃ f ∈ A, IsUnitIn R f ∧ ∃ t ∈ A, ∀ R' ∈ spec A, IsUnitIn R' f → J R' = span R' {t} := by
  classical
  obtain ⟨S, hSf, hSA, ⟨f0, hf0S, hf0⟩, hgen⟩ := hJ A hA hAW
  obtain ⟨g, hg⟩ := hP
  have hloc := hB.spec_iff.1 hR
  have hg0 : g ≠ 0 := by
    rintro rfl
    have : f0 ∈ J R := by rw [hgen R hR]; exact Submodule.subset_span hf0S
    rw [hg] at this; exact hf0 (eq_zero_of_mem_span_zero this)
  have hspan : span R S = span R {g} := (hgen R hR).symm.trans hg
  obtain ⟨t, htS, -, hts⟩ := hB.gen_of_princ hloc.1 hg0 hspan
  have hb : ∀ s ∈ S, ∃ b ∈ A, IsUnitIn R b ∧ b * s ∈ span A {t} := fun s hs =>
    (hB.span_loc hloc.2).1 (by rw [← hts]; exact Submodule.subset_span hs)
  choose! bf hbA hbU hbs using hb
  refine ⟨∏ s ∈ hSf.toFinset, bf s, prod_mem (fun s hs => hbA s (hSf.mem_toFinset.1 hs)),
    isUnitIn_prod _ _ (fun s hs => hbU s (hSf.mem_toFinset.1 hs)), t, hSA htS, fun R' hR' hU => ?_⟩
  have hAR' := le_of_mem_spec hR'
  rw [hgen R' hR']
  apply Set.Subset.antisymm
  · apply Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings.span_subset_span_of_le_of_subset le_rfl
    intro s hs
    have hbu : IsUnitIn R' (bf s) := isUnitIn_of_isUnitIn_prod hSf.toFinset bf
      (fun i hi => hAR' (hbA i (hSf.mem_toFinset.1 hi))) hU (hSf.mem_toFinset.2 hs)
    have h1 : bf s * s ∈ span R' {t} := by
      rw [← span_span_of_le hAR']; exact Submodule.subset_span (hbs s hs)
    have e : s = (⟨(bf s)⁻¹, hbu.2.2⟩ : R') • (bf s * s) := by
      show s = (bf s)⁻¹ * (bf s * s); rw [← mul_assoc, inv_mul_cancel₀ hbu.2.1, one_mul]
    rw [e]; exact Submodule.smul_mem _ _ h1
  · apply Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings.span_subset_span_of_le_of_subset le_rfl
    intro x hx; rw [Set.mem_singleton_iff.1 hx]; exact Submodule.subset_span htS

end

end Desingularization.SemistableReduction.LevelIdeals.Dilatation
