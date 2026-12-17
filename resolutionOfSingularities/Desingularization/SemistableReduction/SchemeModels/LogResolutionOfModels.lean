import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SchemeModels.StalkSpecialization.ParametersOfNormalCrossings
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.SchemeModels.DominationPredicates
import Desingularization.SemistableReduction.SchemeModels.ModelProperties
import Desingularization.StatementDefinitionsSupplement
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels
open Desingularization.SemistableReduction.BallPresentations
universe u

private theorem stalkSubalgebra_mem_spaceOfStalks_aux {k K : Type u} [Field k] [Field K] [Algebra k K]
    {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K) (x : S) :
    M.stalkSubalgebra x ∈ M.spaceOfStalks :=
  Set.mem_range_self x

theorem exists_logResolution_of_functionFieldModel (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (n : ℕ) (hE : Desingularization.SemistableReduction.SchemeModels.InitialFrameTrivialChainProperty k n)
    (hRO : Desingularization.SemistableReduction.SchemeModels.RegularLocusIsOpen k) (hRI : Desingularization.SemistableReduction.SchemeModels.StalkRegularIntegrallyClosedIff k) (hBM : Desingularization.SemistableReduction.SchemeModels.ExistsBlowupModelIsoOffCenter k) (hNM : Desingularization.SemistableReduction.SchemeModels.ExistsNormalizationModelIsoOverNormalLocus k)
    (hNE : Desingularization.SemistableReduction.SchemeModels.NormalizedBlowupEqNormalizationBlowup k) (hVM : Desingularization.SemistableReduction.SchemeModels.IsVarietySpaceOfIntegrallyClosed k) (hIM : Desingularization.SemistableReduction.SchemeModels.IdealOfIdealSheafCoherent k) (hSI : Desingularization.SemistableReduction.SchemeModels.IdealSheafOfCoherentIdeal k) (hPS : Desingularization.SemistableReduction.SchemeModels.ExistsIdealSheafOfPullback k)
    (hMF : Desingularization.SemistableReduction.SchemeModels.ExistsInitialFrameOfModel k) (hS6 : Desingularization.SemistableReduction.SchemeModels.RegularNormalCrossingsModelOfInitialFrame k) (hRN : Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular k) (hCC : Desingularization.SemistableReduction.SchemeModels.CompatibilityClosedUnderComp k) (hPL : Desingularization.SemistableReduction.SchemeModels.StalkSubalgebraMemSpecSelf k)
    (hDU : Desingularization.SemistableReduction.SchemeModels.DominationDeterminesPoint k) (hIO : Desingularization.SemistableReduction.SchemeModels.NotMemSupportOfOneMemIdeal k) (hSR : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncIffRegularParameters k) (X₀ : Scheme.{u}) [IsIntegral X₀]
    (K : Type u) [Field K] [Algebra k K] (M₀ : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel X₀ k K) (htr : Algebra.trdeg k K ≤ n) :
    ∃ (W : Scheme.{u}) (π : W ⟶ X₀) (U : X₀.Opens), Desingularization.IsResolutionIsoOver π U ∧
      (∀ x : X₀, x ∈ U ↔ IsRegularLocalRing (X₀.presheaf.stalk x)) ∧ Desingularization.SemistableReduction.IsStrictNormalCrossingsComplement W (π ⁻¹ᵁ U) := by
  classical
  obtain ⟨U, S, hSi, M, f, I', hUne, hUreg, hfprop, hfiso, hic, hcoh, hprin, hreg, hfU⟩ :=
    StalkSpecialization.exists_principal_model_regular_iff_off_ideal hRO hRI hRN hBM hNM hCC hPL hDU hIO hPS hVM
      hIM M₀
  obtain ⟨F, hFX, hFπ, hFu⟩ := hMF K S M (M.idealOfIdealSheaf I') hic hcoh hprin hreg
  have hseen := hE K F hFu htr
  obtain ⟨I, m, hIcoh, hmcoh, hN1, hN2, h1I, h1m, hregW, hsnc⟩ := hS6 K F hFu hseen
  have hnv : LogRegularModels.IsNormalVariety M.spaceOfStalks := hVM K S M hic
  obtain ⟨S₁, hS₁, M₁, f₁, hf₁p, -, hf₁iso, hM₁, hdom₁, hic₁⟩ :=
    Domination.exists_normalizedBlowup_model_of_isCoherentIdeal hBM hNM hCC hPL hDU hNE hSI M hnv hic I
      (by rw [← hFX]; exact hIcoh) (f ⁻¹ᵁ U) (by
        intro x hx
        have h1 : 1 ∈ M.idealOfIdealSheaf I' (M.stalkSubalgebra x) := (hfU x).1 hx
        apply h1I
        · rw [hFX]; exact stalkSubalgebra_mem_spaceOfStalks_aux M x
        · rw [hFπ]; exact h1)
  have hnv₁ : LogRegularModels.IsNormalVariety M₁.spaceOfStalks := by
    rw [hM₁, ← hFX]; exact hN1
  obtain ⟨S₂, hS₂, M₂, f₂, hf₂p, -, hf₂iso, hM₂, hdom₂, -⟩ :=
    Domination.exists_normalizedBlowup_model_of_isCoherentIdeal hBM hNM hCC hPL hDU hNE hSI M₁ hnv₁ hic₁ m
      (by rw [hM₁, ← hFX]; exact hmcoh) (f₁ ⁻¹ᵁ (f ⁻¹ᵁ U)) (by
        intro x hx
        have h1 : 1 ∈ M.idealOfIdealSheaf I' (M.stalkSubalgebra (f₁ x)) := (hfU (f₁ x)).1 hx
        apply h1m
        · rw [hFX, ← hM₁]; exact stalkSubalgebra_mem_spaceOfStalks_aux M₁ x
        · rw [hFX, hFπ]
          exact Domination.one_mem_pullback_of_one_mem M M₁ _ (hdom₁ x) h1)
  have hmem₂ : ∀ w : S₂, M₂.stalkSubalgebra w ∈
      LogRegularModels.normalizedBlowup (LogRegularModels.normalizedBlowup F.X I) m := by
    intro w
    rw [hFX, ← hM₁, ← hM₂]
    exact stalkSubalgebra_mem_spaceOfStalks_aux M₂ w
  have hd : ∀ v : S₂, LogRegularModels.Dominates (M₂.stalkSubalgebra v) (M.stalkSubalgebra (f₁ (f₂ v))) :=
    fun v => Domination.dominates_trans (hdom₁ (f₂ v)) (hdom₂ v)
  refine ⟨S₂, f₂ ≫ f₁ ≫ f, U, ?_, hUreg, ?_⟩
  · unfold Desingularization.IsResolutionIsoOver
    refine ⟨hS₂, ?_, ?_, hUne, ?_⟩
    · intro w
      exact (hRI K S₂ M₂ w).1.2 (hregW _ (hmem₂ w))
    · infer_instance
    · have h₂ : IsIso (f₂ ∣_ ((f₁ ≫ f) ⁻¹ᵁ U)) := hf₂iso
      have h₁ : IsIso (f₁ ∣_ (f ⁻¹ᵁ U) ≫ f ∣_ U) := @IsIso.comp_isIso _ _ _ _ _ _ _ hf₁iso hfiso
      rw [morphismRestrict_comp, morphismRestrict_comp]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ h₂ h₁
  · intro w
    have hpt : BirationalAlgebra.IsPoint (M₂.stalkSubalgebra w) := by
      have hR := hmem₂ w
      obtain ⟨⟨s, -, -, hs, hW⟩, -⟩ := hN2
      rw [hW] at hR
      simp only [Set.mem_iUnion] at hR
      obtain ⟨A, hA, hRA⟩ := hR
      exact ⟨A, hs A hA, hRA⟩
    refine StalkSpecialization.exists_regularSystemOfParameters_of_normalCrossings hSR M₂ w
      (LogRegularModels.pullback M.spaceOfStalks (M.idealOfIdealSheaf I')) hpt ?_ _ ?_
    · have h := hsnc _ (hmem₂ w)
      rw [hFX, hFπ] at h
      exact h
    · intro w' hw' g hg hrad
      have hsp : f₁ (f₂ w') ⤳ f₁ (f₂ w) := (hw'.map f₂.continuous).map f₁.continuous
      have key := StalkSpecialization.one_mem_idealOfIdealSheaf_iff_isUnit_of_dominates M hPL hDU I' hsp M₂ hw'
        (hd w) (hd w') hg hrad
      rw [← key]
      exact hfU (f₁ (f₂ w'))

theorem logResolutionIsoOverRegularLocus_of_modelProperties (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (n : ℕ) (hE : Desingularization.SemistableReduction.SchemeModels.InitialFrameTrivialChainProperty k n)
    (hInit : Desingularization.SemistableReduction.SchemeModels.ExistsModelOfProjectiveVariety k) (hRO : Desingularization.SemistableReduction.SchemeModels.RegularLocusIsOpen k) (hRI : Desingularization.SemistableReduction.SchemeModels.StalkRegularIntegrallyClosedIff k) (hBM : Desingularization.SemistableReduction.SchemeModels.ExistsBlowupModelIsoOffCenter k) (hNM : Desingularization.SemistableReduction.SchemeModels.ExistsNormalizationModelIsoOverNormalLocus k)
    (hNE : Desingularization.SemistableReduction.SchemeModels.NormalizedBlowupEqNormalizationBlowup k) (hVM : Desingularization.SemistableReduction.SchemeModels.IsVarietySpaceOfIntegrallyClosed k) (hIM : Desingularization.SemistableReduction.SchemeModels.IdealOfIdealSheafCoherent k) (hSI : Desingularization.SemistableReduction.SchemeModels.IdealSheafOfCoherentIdeal k) (hPS : Desingularization.SemistableReduction.SchemeModels.ExistsIdealSheafOfPullback k)
    (hMF : Desingularization.SemistableReduction.SchemeModels.ExistsInitialFrameOfModel k) (hS6 : Desingularization.SemistableReduction.SchemeModels.RegularNormalCrossingsModelOfInitialFrame k) (hRN : Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular k) (hCC : Desingularization.SemistableReduction.SchemeModels.CompatibilityClosedUnderComp k) (hPL : Desingularization.SemistableReduction.SchemeModels.StalkSubalgebraMemSpecSelf k)
    (hDU : Desingularization.SemistableReduction.SchemeModels.DominationDeterminesPoint k) (hIO : Desingularization.SemistableReduction.SchemeModels.NotMemSupportOfOneMemIdeal k) (hSR : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncIffRegularParameters k) : Desingularization.SemistableReduction.SchemeModels.LogResolutionIsoOverRegularLocus k n := by
  unfold LogResolutionIsoOverRegularLocus
  intro X hX hdim
  obtain ⟨hXi, K, _, _, M₀, htr⟩ := hInit X hX
  exact exists_logResolution_of_functionFieldModel k n hE hRO hRI hBM hNM hNE hVM hIM hSI hPS hMF hS6 hRN hCC hPL
    hDU hIO hSR X K M₀ (htr n hdim)

theorem logResolutionOfSeparatedFiniteTypeSchemes_of_modelProperties (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (n : ℕ) (hE : Desingularization.SemistableReduction.SchemeModels.InitialFrameTrivialChainProperty k n)
    (hRO : Desingularization.SemistableReduction.SchemeModels.RegularLocusIsOpen k) (hRI : Desingularization.SemistableReduction.SchemeModels.StalkRegularIntegrallyClosedIff k) (hBM : Desingularization.SemistableReduction.SchemeModels.ExistsBlowupModelIsoOffCenter k) (hNM : Desingularization.SemistableReduction.SchemeModels.ExistsNormalizationModelIsoOverNormalLocus k)
    (hNE : Desingularization.SemistableReduction.SchemeModels.NormalizedBlowupEqNormalizationBlowup k) (hVM : Desingularization.SemistableReduction.SchemeModels.IsVarietySpaceOfIntegrallyClosed k) (hIM : Desingularization.SemistableReduction.SchemeModels.IdealOfIdealSheafCoherent k) (hSI : Desingularization.SemistableReduction.SchemeModels.IdealSheafOfCoherentIdeal k) (hPS : Desingularization.SemistableReduction.SchemeModels.ExistsIdealSheafOfPullback k)
    (hMF : Desingularization.SemistableReduction.SchemeModels.ExistsInitialFrameOfModel k) (hS6 : Desingularization.SemistableReduction.SchemeModels.RegularNormalCrossingsModelOfInitialFrame k) (hRN : Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular k) (hCC : Desingularization.SemistableReduction.SchemeModels.CompatibilityClosedUnderComp k) (hPL : Desingularization.SemistableReduction.SchemeModels.StalkSubalgebraMemSpecSelf k)
    (hDU : Desingularization.SemistableReduction.SchemeModels.DominationDeterminesPoint k) (hIO : Desingularization.SemistableReduction.SchemeModels.NotMemSupportOfOneMemIdeal k) (hSR : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncIffRegularParameters k) : Desingularization.SemistableReduction.SchemeModels.LogResolutionOfSeparatedFiniteTypeSchemes k n := by
  unfold LogResolutionOfSeparatedFiniteTypeSchemes
  intro X s hXi hsep hft hqc hdim
  let _ : Algebra k X.functionField := (DegreeZeroModels.baseFieldToFunctionField s).toAlgebra
  exact exists_logResolution_of_functionFieldModel k n hE hRO hRI hBM hNM hNE hVM hIM hSI hPS hMF hS6 hRN hCC hPL
    hDU hIO hSR X X.functionField (DegreeZeroModels.modelOfMorphismToSpec s)
    (DegreeZeroModels.trdeg_functionField_le_of_topologicalKrullDim_le s n hdim)

end Desingularization.SemistableReduction.SchemeModels
