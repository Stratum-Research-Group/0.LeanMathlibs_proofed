import Foliation.AllRanks.Global.LocalGoodness.ListPullback
import Foliation.Curves.GlobalStep.SeeingFunctionsBasics
import Foliation.Curves.GlobalStep.GradedVarietyFactsOverPerfectField

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem FoliationSetting.exists_completeSmoothModel (hS : FoliationSetting K F X π) :
    ∃ (s : ℕ) (AX : Fin s → Subalgebra k K), X = spaceOfAffineCharts AX ∧ Statement.CompleteModels.IsCompleteModel k AX ∧
      Statement.CompleteModels.IsSmoothModel k AX :=
  hS.2.2.2.2.2.2.2.2.2.2.1

theorem FoliationSetting.involutive (hS : FoliationSetting K F X π) : ∀ Y ∈ F, ∀ Z ∈ F, ⁅Y, Z⁆ ∈ F :=
  hS.2.2.2.2.2.2.2.2.2.2.2.1

theorem FoliationSetting.trdeg (hS : FoliationSetting K F X π) : ∃ nd : ℕ, Algebra.trdeg k K = nd :=
  hS.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem FoliationSetting.finiteDim (hS : FoliationSetting K F X π) : F.FG :=
  hS.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem pull_invertible_of_isFrameOpen (hS : FoliationSetting K F X π) (ff : FrameData K F X π) {V : Model k K}
    (hV : ff.IsFrameOpen V) : ∀ R ∈ V, ∃ g : K, g ≠ 0 ∧ pullback X π R = spanIn R {g} := by
  haveI : CharZero k := hS.2.1
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  intro R hR
  obtain ⟨WV, hWV, hVo, hdom⟩ := exists_ambientVariety_of_isFrameOpen ff hV
  obtain ⟨R₂, hR₂, hd⟩ := hdom R (hVo.1 hR)
  obtain ⟨J, -, -, hWJ, hinv⟩ := ff.isNormalizedBlowupModel
  obtain ⟨g, hg0, hg⟩ := hinv R₂ hR₂
  have hR₂' : R₂ ∈ normalizedBlowup X J := by rw [← hWJ]; exact hR₂
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd0⟩ := hR₂'
  exact ⟨g, hg0, Seeing.pull_principal_of_dominates hS.2.2.2.2.1 π hR₀ (isLocalSubalgebra_of_mem_variety ff.isNormalVariety hR₂)
    (isLocalSubalgebra_of_mem_variety hWV (hVo.1 hR)) hd0 hd hg⟩

theorem pull_invertible_of_subset {V V₁ : Model k K}
    (h : ∀ R ∈ V, ∃ g : K, g ≠ 0 ∧ pullback X π R = spanIn R {g}) (hV₁ : V₁ ⊆ V) :
    ∀ R ∈ V₁, ∃ g : K, g ≠ 0 ∧ pullback X π R = spanIn R {g} :=
  fun R hR => h R (hV₁ hR)

theorem isOverResidualLocus_of_dominates [Desingularization.PerfectBaseField k] (ff : FrameData K F X π) {R R₁ : Subalgebra k K} (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R)
    (hR₁ : R₁ ∈ ff.model) (hd : Dominates R R₁) (h : ff.IsOverResidualLocus R) : ff.IsOverResidualLocus R₁ := by
  unfold FrameData.IsOverResidualLocus at *
  intro h1
  apply h
  rw [pull_eq_of_dominates ff.isNormalVariety subset_rfl _ hR hR₁ hd]
  rw [pull_eq_of_dominates ff.isNormalVariety subset_rfl _ (isLocalSubalgebra_of_mem_variety ff.isNormalVariety hR₁) hR₁ ⟨le_rfl, subset_rfl⟩] at h1
  rw [← spanIn_spanIn hd.1]
  exact Submodule.subset_span h1

theorem FrameChangeData.isOverResidualLocus_of_isFrameOpenIn (hS : FoliationSetting K F X π) {ff ff₁ : FrameData K F X π}
    (S : FrameChangeData K F X π ff ff₁) {W₂ V₂ : Model k K} (h1 : ff₁.IsFrameOpenIn W₂ V₂) {R : Subalgebra k K}
    (hR : R ∈ V₂) (h : ff₁.IsOverResidualLocus R) : ff.IsOverResidualLocus R := by
  haveI : CharZero k := hS.2.1
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have key : ∃ R₁ ∈ ff₁.model, Dominates R R₁ ∧ Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := by
    rcases Set.eq_empty_or_nonempty ff₁.residualLocus with hB | hB
    · obtain ⟨-, hO⟩ := h1.2 hB
      have hRW : R ∈ ff₁.model := ff₁.isOpenIn_adaptedNbhd.1 (hO.1 hR)
      exact ⟨R, hRW, ⟨le_rfl, subset_rfl⟩, isLocalSubalgebra_of_mem_variety ff₁.isNormalVariety hRW⟩
    · obtain ⟨⟨J, hJ, rfl⟩, hVo, -⟩ := h1.1 hB
      have hRl := isLocalSubalgebra_of_mem_variety ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k).var ff₁.isNormalVariety hJ.1).1 (hVo.1 hR)
      obtain ⟨R₁, hR₁, -, -, -, -, -, -, hd⟩ := hVo.1 hR
      exact ⟨R₁, hR₁, hd, hRl⟩
  obtain ⟨R₁, hR₁, hd, hRl⟩ := key
  have h₂ : ff.IsOverResidualLocus R₁ := S.isOverResidualLocus_of_inner_isOverResidualLocus R₁ hR₁ (isOverResidualLocus_of_dominates ff₁ hRl hR₁ hd h)
  obtain ⟨J', -, hW₁⟩ := S.isFrameBlowupModel_innerModel
  have hR₁' : R₁ ∈ normalizedBlowup ff.model J' := by rw [← hW₁]; exact hR₁
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd0⟩ := hR₁'
  by_contra hn
  exact not_isOverResidualLocus_of_dominates ff hRl (isLocalSubalgebra_of_mem_variety ff₁.isNormalVariety hR₁) hR₀ hd hd0 hn h₂

end Foliation.AllRanks.Global.LocalGoodness
