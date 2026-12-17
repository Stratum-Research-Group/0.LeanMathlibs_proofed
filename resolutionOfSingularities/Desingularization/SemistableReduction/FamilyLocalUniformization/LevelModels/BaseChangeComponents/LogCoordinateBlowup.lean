import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.TrivialFrames
import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.NormalizedTube
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.FormUniformizer
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EventualSpreadingOut
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.ChartNormalization
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.LevelBlowupSemistable
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ExistsForm
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.GoodModelsOfTrivialFrame
open scoped NNReal
universe u

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ValuationCenter
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem mem_normalizedBlowup_of_one_mem {W : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace vk K} (hW : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety W) {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf vk K} (hJ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf W J) {R : Subalgebra vk.integer K}
    (hR : R ∈ W) (h1 : (1 : K) ∈ J R) : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup W J := by
  obtain ⟨A, hA, hRA, -⟩ := Desingularization.SemistableReduction.SemistableCharts.ValuationCenter.exists_isAffineChart_of_mem hW hR
  have hnA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A = A :=
    le_antisymm (Algebra.adjoin_le fun x hx => hA.2.2 x hx) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.le_normalization A)
  have hnor : ∀ x : K, IsIntegral R x → x ∈ R :=
    fun x hx => Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.mem_of_isIntegral_of_mem_spec_normalization (A := A) (by rw [hnA]; exact hRA) hx
  have e1 : Algebra.adjoin vk.integer ((R : Set K) ∪ (fun f => f / 1) '' J R) = R := by
    apply le_antisymm
    · refine Algebra.adjoin_le ?_
      rintro x (hx | ⟨f, hf, rfl⟩)
      · exact hx
      · show f / 1 ∈ R
        rw [div_one]
        exact Desingularization.SemistableReduction.SemistableCharts.ValuationCenter.apply_subset_of_isCoherentIdealSheaf hW hJ hR hf
    · exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have e2 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization R = R :=
    le_antisymm (Algebra.adjoin_le fun x hx => hnor x hx) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.le_normalization R)
  exact ⟨R, hR, 1, h1, one_ne_zero, R, by rw [e1, e2], Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_self (Desingularization.SemistableReduction.SemistableCharts.ValuationCenter.isLocalSubalgebra_of_mem hW hR),
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.dominates_refl R⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ValuationCenter

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ValuationCenter

theorem existsIdealWithLogCoordinates_of_normalizedBlowupIsVariety (hNV : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupIsVariety.{u}) (hSp : Desingularization.SemistableReduction.LevelSubrings.EventuallySpreadingOutExists.{u}) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsIdealWithLogCoordinatesOfExtension.{u} := by
  intro p _ kk _ _ _ g hRFT K _ _ hF F c hc hπ _ hE
  have hQπ : F.IsAdmissibleIdeal F.X F.π := ⟨F.idl, F.πinv, fun R hR f hf => by
    rw [Desingularization.SemistableReduction.SemistableCharts.ValuationCenter.pullback_eq_of_mem F.var F.idl hR] at hf
    exact ⟨Desingularization.SemistableReduction.SemistableCharts.ValuationCenter.apply_subset_of_isCoherentIdealSheaf F.var F.idl hR hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩⟩
  have hst : c.IsStableIdeal F.X F.π := ⟨hQπ, fun m hm => by simp [hc] at hm⟩
  obtain ⟨I, hIst, hsee, -⟩ := hE F.π F.π F.π F.π (1 / 3) (1 / 2) hst hst hst hst (by norm_num) (by norm_num)
    (fun w hw hle => by
      exfalso
      rw [hw.2] at hle
      linarith [Real.exp_pos (-1)])
  have hQI := hIst.1
  have hWvar := hNV kk g K F.X I hRFT F.var hQI.1
  have hWunit : ∀ R ∈ F.X, (1 : K) ∈ I R → R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup F.X I :=
    fun R hR h1 => Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ValuationCenter.mem_normalizedBlowup_of_one_mem F.var hQI.1 hR h1
  have hover : ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup F.X I, ∃ R₀ ∈ F.X, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R R₀ :=
    fun R ⟨R₀, hR₀, _, _, _, _, _, _, hd⟩ => ⟨R₀, hR₀, hd⟩
  have hpull : ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup F.X I, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F.X F.π R = Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K R := fun R hR => by
    obtain ⟨R₀, hR₀, hd⟩ := hover R hR
    exact Desingularization.SemistableReduction.SemistableCharts.ValuationCenter.pullback_eq_span_of_forall_eq_span F.var (S := {algebraMap g.Eb K g.π}) (fun R' _ => by rw [hπ]; rfl)
      (Desingularization.SemistableReduction.SemistableCharts.ValuationCenter.isLocalSubalgebra_of_mem hWvar hR) hR₀ hd
  obtain ⟨L₁⟩ : Nonempty (Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) := by
    obtain ⟨s, hs⟩ := hF
    exact _root_.Desingularization.SemistableReduction.LevelSubrings.existsForm kk g K (IntermediateField.fg_top_iff.1 ⟨s, hs⟩)
  obtain ⟨L, hL⟩ := hSp kk g K (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup F.X I) hWvar ⟨L₁⟩
  obtain ⟨sp⟩ := hL L le_rfl
  have hunitI : ∀ R ∈ F.X, (1 : K) ∈ F.π R → (1 : K) ∈ I R := by
    intro R hR h1
    have h2 : (1 : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F.X F.π R := by rw [Desingularization.SemistableReduction.SemistableCharts.ValuationCenter.pullback_eq_of_mem F.var F.idl hR]; exact h1
    have := Desingularization.SemistableReduction.SemistableCharts.ValuationCenter.one_mem_span_of_one_mem_radical (hQI.2.2 R hR h2)
    rwa [Desingularization.SemistableReduction.SemistableCharts.ValuationCenter.span_apply_eq_of_isCoherentIdealSheaf F.var hQI.1 hR] at this
  have hgood : ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup F.X I, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F.X F.π) R := by
    intro R hR
    obtain ⟨R₀, hR₀, hd⟩ := hover R hR
    by_cases hZ : (1 : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F.X F.π R
    · have hloc := Desingularization.SemistableReduction.SemistableCharts.ValuationCenter.isLocalSubalgebra_of_mem hWvar hR
      have h1 := Desingularization.SemistableReduction.SemistableCharts.ValuationCenter.one_mem_of_one_mem_pullback F.var F.idl hloc hR₀ hd hZ
      have hR₀W : R₀ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup F.X I := hWunit R₀ hR₀ (hunitI R₀ hR₀ h1)
      have e : R = R₀ := Desingularization.SemistableReduction.SemistableCharts.ValuationCenter.eq_of_dominates_of_dominates hWvar hloc hR hR₀W (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.dominates_refl R) hd
      subst e
      have hg := F.reg R hR₀ h1
      unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates at hg ⊢
      rwa [Desingularization.SemistableReduction.SemistableCharts.ValuationCenter.pullback_eq_of_mem F.var F.idl hR₀]
    · have hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R := ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_uniformizer_mem_subalgebra g R, fun hu => hZ (by
        rw [hpull R hR]
        exact Desingularization.SemistableReduction.SemistableCharts.ValuationCenter.one_mem_span_of_inv_mem (Submodule.subset_span rfl) hu.2.1 hu.2.2)⟩
      obtain ⟨w, hw, hwc⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ValuationCenter.exists_valuation_le_one_of_isVertical L sp hR hV
      obtain ⟨z, hzL, hzR, hc⟩ := Desingularization.SemistableReduction.SemistableCharts.ValuationCenter.exists_mem_normalizedTube_hasCenter F hR₀ hd w hw hwc
      obtain ⟨R', hR', hc', C, -⟩ := hsee z hzL
      rw [Desingularization.SemistableReduction.SemistableCharts.ValuationCenter.hasCenter_unique hWvar hzR hR hR' hc hc']
      exact ⟨C⟩
  refine ⟨I, hQI.1, fun R hR f hf => hQI.2.2 R hR (by rw [Desingularization.SemistableReduction.SemistableCharts.ValuationCenter.pullback_eq_of_mem F.var F.idl hR, hπ]; exact hf),
    hWvar, fun R hR => ?_⟩
  have := hgood R hR
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates at this ⊢
  rwa [hpull R hR] at this

theorem existsLogCoordinateBlowup_of_normalizedBlowupIsVariety (hNV : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupIsVariety.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLogCoordinateBlowupOfExtensionProperty.{u} :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsLogCoordinateBlowup_of_existsIdealWithLogCoordinates (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsIdealWithLogCoordinates_of_normalizedBlowupIsVariety hNV Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.eventuallySpreadingOutExists)

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
