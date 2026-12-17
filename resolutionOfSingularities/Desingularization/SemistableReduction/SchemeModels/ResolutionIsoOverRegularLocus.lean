import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SchemeModels.Domination.PrincipalModelRegularOffIdeal
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.SchemeModels.DominationPredicates
import Desingularization.SemistableReduction.SchemeModels.ModelProperties
import Desingularization.StatementDefinitionsSupplement
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels
open Desingularization.SemistableReduction.BallPresentations
universe u

theorem resolutionIsoOverRegularLocus_of_modelProperties (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (n : ℕ) (hE : Desingularization.SemistableReduction.SchemeModels.InitialFrameTrivialChainProperty k n)
    (hInit : Desingularization.SemistableReduction.SchemeModels.ExistsModelOfProjectiveVariety k) (hRO : Desingularization.SemistableReduction.SchemeModels.RegularLocusIsOpen k) (hRI : Desingularization.SemistableReduction.SchemeModels.StalkRegularIntegrallyClosedIff k) (hBM : Desingularization.SemistableReduction.SchemeModels.ExistsBlowupModelIsoOffCenter k) (hNM : Desingularization.SemistableReduction.SchemeModels.ExistsNormalizationModelIsoOverNormalLocus k)
    (hNE : Desingularization.SemistableReduction.SchemeModels.NormalizedBlowupEqNormalizationBlowup k) (hVM : Desingularization.SemistableReduction.SchemeModels.IsVarietySpaceOfIntegrallyClosed k) (hIM : Desingularization.SemistableReduction.SchemeModels.IdealOfIdealSheafCoherent k) (hSI : Desingularization.SemistableReduction.SchemeModels.IdealSheafOfCoherentIdeal k) (hPS : Desingularization.SemistableReduction.SchemeModels.ExistsIdealSheafOfPullback k)
    (hMF : Desingularization.SemistableReduction.SchemeModels.ExistsInitialFrameOfModel k) (hS6 : Desingularization.SemistableReduction.SchemeModels.RegularModelOfInitialFrame k) (hRN : Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular k) (hCC : Desingularization.SemistableReduction.SchemeModels.CompatibilityClosedUnderComp k) (hPL : Desingularization.SemistableReduction.SchemeModels.StalkSubalgebraMemSpecSelf k)
    (hDU : Desingularization.SemistableReduction.SchemeModels.DominationDeterminesPoint k) (hIO : Desingularization.SemistableReduction.SchemeModels.NotMemSupportOfOneMemIdeal k) : Desingularization.ResolutionIsoOverRegularLocus k n := by
  intro X hX hdim
  obtain ⟨hXi, K, _, _, M₀, htr⟩ := hInit X hX
  obtain ⟨U, S, hS, M, f, π, hUne, hUreg, hfP, hfU, hMic, hπc, hπP, hπreg, hfπ⟩ :=
    Domination.exists_principal_model_regular_off_ideal hRO hRI hRN hBM hNM hCC hPL hDU hIO hPS hVM hIM M₀
  obtain ⟨F, hFX, hFπ, hPU⟩ := hMF K S M π hMic hπc hπP hπreg
  obtain ⟨I, m, hIc, hmc, -, -, hπI, hpm, hreg⟩ := hS6 K F hPU (hE K F hPU (htr n hdim))
  rw [hFX] at hIc hmc hpm hreg hπI
  rw [hFπ] at hpm hπI
  have hV : ∀ x ∈ f ⁻¹ᵁ U, (1 : K) ∈ I (M.stalkSubalgebra x) := fun x hx =>
    hπI _ ⟨x, rfl⟩ (hfπ x hx)
  obtain ⟨S₁, hS₁, M₁, g₁, hg₁P, -, hg₁U, hM₁sp, hM₁dom, hM₁ic⟩ :=
    Domination.exists_normalizedBlowup_model_of_isCoherentIdeal hBM hNM hCC hPL hDU hNE hSI M
      (hVM K S M hMic) hMic I hIc (f ⁻¹ᵁ U) hV
  have hV₁ : ∀ y ∈ (g₁ ≫ f) ⁻¹ᵁ U, (1 : K) ∈ m (M₁.stalkSubalgebra y) := by
    intro y hy
    have hy' : f.base (g₁.base y) ∈ U := by simpa using hy
    refine hpm _ (hM₁sp ▸ ⟨y, rfl⟩) ?_
    exact Domination.one_mem_pullback_of_one_mem M M₁ π (hM₁dom y) (hfπ _ hy')
  obtain ⟨S₂, hS₂, M₂, g₂, hg₂P, -, hg₂U, hM₂sp, -, -⟩ :=
    Domination.exists_normalizedBlowup_model_of_isCoherentIdeal hBM hNM hCC hPL hDU hNE hSI M₁
      (hVM K S₁ M₁ hM₁ic) hM₁ic m (hM₁sp ▸ hmc) ((g₁ ≫ f) ⁻¹ᵁ U) hV₁
  have := hfP
  have := hg₁P
  have := hg₂P
  refine ⟨S₂, g₂ ≫ g₁ ≫ f, U, ⟨hS₂, ?_, inferInstance, hUne, ?_⟩, hUreg⟩
  · intro w
    refine ((hRI K S₂ M₂ w).1).mpr (hreg _ ?_)
    rw [← hM₁sp, ← hM₂sp]
    exact ⟨w, rfl⟩
  · rw [morphismRestrict_comp, morphismRestrict_comp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hg₂U (@IsIso.comp_isIso _ _ _ _ _ _ _ hg₁U hfU)

end Desingularization.SemistableReduction.SchemeModels
