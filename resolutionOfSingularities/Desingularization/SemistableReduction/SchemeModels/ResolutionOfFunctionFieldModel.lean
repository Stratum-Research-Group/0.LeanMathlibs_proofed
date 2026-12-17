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

theorem exists_resolution_of_functionFieldModel (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (n : ℕ) (hE : Desingularization.SemistableReduction.SchemeModels.InitialFrameTrivialChainProperty k n)
    (hRO : Desingularization.SemistableReduction.SchemeModels.RegularLocusIsOpen k) (hRI : Desingularization.SemistableReduction.SchemeModels.StalkRegularIntegrallyClosedIff k) (hBM : Desingularization.SemistableReduction.SchemeModels.ExistsBlowupModelIsoOffCenter k) (hNM : Desingularization.SemistableReduction.SchemeModels.ExistsNormalizationModelIsoOverNormalLocus k)
    (hNE : Desingularization.SemistableReduction.SchemeModels.NormalizedBlowupEqNormalizationBlowup k) (hVM : Desingularization.SemistableReduction.SchemeModels.IsVarietySpaceOfIntegrallyClosed k) (hIM : Desingularization.SemistableReduction.SchemeModels.IdealOfIdealSheafCoherent k) (hSI : Desingularization.SemistableReduction.SchemeModels.IdealSheafOfCoherentIdeal k) (hPS : Desingularization.SemistableReduction.SchemeModels.ExistsIdealSheafOfPullback k)
    (hMF : Desingularization.SemistableReduction.SchemeModels.ExistsInitialFrameOfModel k) (hS6 : Desingularization.SemistableReduction.SchemeModels.RegularModelOfInitialFrame k) (hRN : Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular k) (hCC : Desingularization.SemistableReduction.SchemeModels.CompatibilityClosedUnderComp k) (hPL : Desingularization.SemistableReduction.SchemeModels.StalkSubalgebraMemSpecSelf k)
    (hDU : Desingularization.SemistableReduction.SchemeModels.DominationDeterminesPoint k) (hIO : Desingularization.SemistableReduction.SchemeModels.NotMemSupportOfOneMemIdeal k) (X₀ : Scheme.{u}) [IsIntegral X₀] (K : Type u) [Field K] [Algebra k K]
    (M₀ : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel X₀ k K) (htr : Algebra.trdeg k K ≤ n) :
    ∃ (W : Scheme.{u}) (π : W ⟶ X₀) (U : X₀.Opens), Desingularization.IsResolutionIsoOver π U ∧
      ∀ x : X₀, x ∈ U ↔ IsRegularLocalRing (X₀.presheaf.stalk x) := by
  obtain ⟨U, S, hS, M, f, π, hUne, hUreg, hfp, hfU, hMic, hπc, hπp, hπreg, hπU⟩ :=
    Domination.exists_principal_model_regular_off_ideal hRO hRI hRN hBM hNM hCC hPL hDU hIO hPS hVM hIM M₀
  obtain ⟨F, hFX, hFπ, hFP⟩ := hMF K S M π hMic hπc hπp hπreg
  have hsee := hE K F hFP htr
  obtain ⟨I, m, hIc, hmc, _hv1, _hv2, hπI, hπm, hreg⟩ := hS6 K F hFP hsee
  rw [hFX] at hIc hπI hπm hmc hreg
  rw [hFπ] at hπI hπm
  have hV₀ : ∀ x ∈ f ⁻¹ᵁ U, (1 : K) ∈ I (M.stalkSubalgebra x) := fun x hx =>
    hπI _ ⟨x, rfl⟩ (hπU x hx)
  obtain ⟨S₁, hS₁, M₁, g₁, hg₁p, _hg₁c, hg₁V, hM₁sp, hdom₁, hic₁⟩ :=
    Domination.exists_normalizedBlowup_model_of_isCoherentIdeal hBM hNM hCC hPL hDU hNE hSI M
      (hVM K S M hMic) hMic I hIc (f ⁻¹ᵁ U) hV₀
  rw [← hM₁sp] at hmc hπm hreg
  have hV₁ : ∀ x ∈ g₁ ⁻¹ᵁ (f ⁻¹ᵁ U), (1 : K) ∈ m (M₁.stalkSubalgebra x) := fun x hx =>
    hπm _ ⟨x, rfl⟩ (Domination.one_mem_pullback_of_one_mem M M₁ π (hdom₁ x) (hπU _ hx))
  obtain ⟨S₂, hS₂, M₂, g₂, hg₂p, _hg₂c, hg₂V, hM₂sp, _hdom₂, _hic₂⟩ :=
    Domination.exists_normalizedBlowup_model_of_isCoherentIdeal hBM hNM hCC hPL hDU hNE hSI M₁
      (hVM K S₁ M₁ hic₁) hic₁ m hmc (g₁ ⁻¹ᵁ (f ⁻¹ᵁ U)) hV₁
  rw [← hM₂sp] at hreg
  refine ⟨S₂, g₂ ≫ g₁ ≫ f, U, ⟨hS₂, fun w => (hRI K S₂ M₂ w).1.2 (hreg _ ⟨w, rfl⟩), ?_, hUne, ?_⟩, hUreg⟩
  · have := hfp; have := hg₁p; have := hg₂p
    infer_instance
  · have h2 : IsIso (g₂ ∣_ (g₁ ≫ f) ⁻¹ᵁ U) := by
      rw [Scheme.Hom.comp_preimage]; exact hg₂V
    rw [morphismRestrict_comp, morphismRestrict_comp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h2 (@IsIso.comp_isIso _ _ _ _ _ _ _ hg₁V hfU)

end Desingularization.SemistableReduction.SchemeModels
