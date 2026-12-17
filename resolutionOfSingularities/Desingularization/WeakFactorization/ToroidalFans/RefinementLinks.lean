import Desingularization.WeakFactorization.WallCrossing.TowersOverBase
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBoundsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ComponentDecompositionSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ConductorSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationGeneratorsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToroidalFans
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.WeakFactorization Desingularization.WeakFactorization.MonomialFans.ModelComposition WallCrossing

universe u

variable (k : Type u) [Field k]

theorem refinement_link [Desingularization.PerfectBaseField k] : RefinementLink'.{u} k := by
  intro K _ _ W D K₁ K₂ hW hD hG hK₁ hK₁m hK₂ hK₂m
  have hSSP := ChartProperties.subalgebraSpectrumProperties k
  have hNVP := ChartProperties.normalVarietyProperties k
  have hCIP := ChartProperties.idealSheafAxioms k
  have hNB := ChartProperties.normalizedBlowupChartDescription k
  have hDF := LogCharts.LogChartProperties.dimensionFormulaAtPoint k
  have hmono : ∀ J : LogRegularModels.IdealSheaf k K, (∀ R ∈ W, LogRegularModels.IsMonomialIdeal D J R) →
      ∀ R ∈ W, LogRegularModels.IsMonomialIdeal (LogRegularModels.pullback W D) J R := by
    intro J hJ R hR
    have h := hJ R hR
    unfold LogRegularModels.IsMonomialIdeal at h ⊢
    rw [monomials_pullback_eq hCIP hW hD hR]
    exact h
  have hgood : IsGoodModelOver W D W := goodSet_self hCIP hW hD hG
  obtain ⟨V', ⟨m, hm, hmm, rfl⟩, hV', -⟩ :=
    ChartProperties.toricResolutionPrincipalizing k K W D W [K₁, K₂] hgood (by
      intro J hJ
      simp at hJ
      rcases hJ with rfl | rfl
      · exact ⟨hK₁, hmono _ hK₁m⟩
      · exact ⟨hK₂, hmono _ hK₂m⟩)
  have hmD : ∀ R ∈ W, LogRegularModels.IsMonomialIdeal D m R := by
    intro R hR
    have h := hmm R hR
    unfold LogRegularModels.IsMonomialIdeal at h ⊢
    rw [monomials_pullback_eq hCIP hW hD hR] at h
    exact h
  obtain ⟨hVm, -, -, -⟩ := hNB.var hW hm
  have hsnc : ∀ R ∈ LogRegularModels.normalizedBlowup W m,
      LogRegularModels.IsRegularWithNormalCrossings (LogRegularModels.pullback W D) R :=
    fun R hR => (hV' R hR).1
  have hfac : ∀ J : LogRegularModels.IdealSheaf k K, LogRegularModels.IsCoherentIdeal W J →
      (∀ R ∈ LogRegularModels.normalizedBlowup W m, IsPrincipalAt (LogRegularModels.pullback W J) R) →
      ∃ L : LogRegularModels.IdealSheaf k K,
        LogRegularModels.IsCoherentIdeal (LogRegularModels.normalizedBlowup W J) L ∧
        (∀ R ∈ LogRegularModels.normalizedBlowup W J,
          LogRegularModels.IsMonomialIdeal (LogRegularModels.pullback W D) L R) ∧
        LogRegularModels.normalizedBlowup (LogRegularModels.normalizedBlowup W J) L =
          LogRegularModels.normalizedBlowup W m := by
    intro J hJ hJp
    obtain ⟨hVJ, -, -, -⟩ := hNB.var hW hJ
    have hover : LiesOver (LogRegularModels.normalizedBlowup W J) W := normalizedBlowup_over
    refine ⟨LogRegularModels.pullback W m, ImageLattices.isIdealSheaf_pullback hCIP hW hVJ hover hm, ?_, ?_⟩
    · intro R hR
      exact isMonomialIdeal_pullback hCIP hW hD hmm (isLocal_of_mem_variety hSSP hNVP hVJ hR) (hover R hR)
    · rw [← NormalizedBlowupProperties.normalizedBlowup_mulIdeal hSSP hNVP hCIP hNB hW hJ hm,
        NormalizedBlowupProperties.mulIdeal_comm J m,
        NormalizedBlowupProperties.normalizedBlowup_mulIdeal hSSP hNVP hCIP hNB hW hm hJ]
      exact NormalizedBlowupComp.normalizedBlowup_eq_self_of_isPrincipalAt hNVP hNB hVm
        (ImageLattices.isIdealSheaf_pullback hCIP hW hVm normalizedBlowup_over hJ) hJp
  obtain ⟨L₁, h1, h1m, h1e⟩ := hfac K₁ hK₁ (fun R hR => (hV' R hR).2 K₁ (by simp))
  obtain ⟨L₂, h2, h2m, h2e⟩ := hfac K₂ hK₂ (fun R hR => (hV' R hR).2 K₂ (by simp))
  refine ⟨m, hm, hmD, ?_, hsnc, ⟨L₁, h1, h1m, h1e⟩, ⟨L₂, h2, h2m, h2e⟩⟩
  intro R hR
  have := SemistableReduction.SchemeModels.RegularParameters.isLocalRing_of_mem hVm hR
  exact (LogCharts.SncRegularity.isRegularLocalRing_and_exists_params_of_snc hSSP hDF
    (LogRegularModels.pullback W D) R (ToricResolution.MonomialIdeals.isPoint_of_mem hVm hR) (hsnc R hR)).1

theorem wall_zigzag_of [Desingularization.PerfectBaseField k] (hB : BarycentricTowerExists.{u} k) (hL : ToricLink'.{u} k) : WallZigzagOfFans'.{u} k := by
  intro hT K _ _ Y I W D Jp Jm hY hI hW hD hG hWM hWD hJp hJpo hregp hsncp htorp hJm hJmo hregm hsncm htorm
  have hSSP := ChartProperties.subalgebraSpectrumProperties k
  have hNVP := ChartProperties.normalVarietyProperties k
  have hNB := ChartProperties.normalizedBlowupChartDescription k
  obtain ⟨Mp, Bp, np, ξp, hMp, hMpm, hzp, hsp, hmodp, hBIp, hBp, hpbp⟩ :=
    WallCrossing.wall_side k K Y I W D Jp hY hI hW hD hG hWM hWD hB hJp hJpo hregp hsncp htorp
  obtain ⟨Mm, Bm, nm, ξm, hMm, hMmm, hzm, hsm, hmodm, hBIm, hBm, hpbm⟩ :=
    WallCrossing.wall_side k K Y I W D Jm hY hI hW hD hG hWM hWD hB hJm hJmo hregm hsncm htorm
  obtain ⟨K', -, -, hK'reg, hK'snc, ⟨L₁, h1, h1m, h1e⟩, ⟨L₂, h2, h2m, h2e⟩⟩ :=
    refinement_link k K W D Mp Mm hW hD hG hMp hMpm hMm hMmm
  have key : ∀ (M B : LogRegularModels.IdealSheaf k K) (n : ℕ) (ξ : Fin n → Subalgebra k K)
      (L : LogRegularModels.IdealSheaf k K),
      SncSimplicial (LogRegularModels.normalizedBlowup W M) B ξ →
      IsModel Y I (LogRegularModels.normalizedBlowup W M) →
      (∀ R ∈ LogRegularModels.normalizedBlowup W M, (1 : K) ∈ LogRegularModels.pullback Y I R → (1 : K) ∈ B R) →
      (∀ R ∈ LogRegularModels.normalizedBlowup W M, B R = LogRegularModels.pullback W D R) →
      (∀ R, IsLocalSubalgebra R → (∃ R₀ ∈ LogRegularModels.normalizedBlowup W M, LogRegularModels.Dominates R R₀) →
        LogRegularModels.pullback (LogRegularModels.normalizedBlowup W M) B R = LogRegularModels.pullback W D R) →
      LogRegularModels.IsCoherentIdeal (LogRegularModels.normalizedBlowup W M) L →
      (∀ R ∈ LogRegularModels.normalizedBlowup W M,
        LogRegularModels.IsMonomialIdeal (LogRegularModels.pullback W D) L R) →
      LogRegularModels.normalizedBlowup (LogRegularModels.normalizedBlowup W M) L =
        LogRegularModels.normalizedBlowup W K' →
      Zigzag Y I (LogRegularModels.normalizedBlowup W K') (LogRegularModels.normalizedBlowup W M) := by
    intro M B n ξ L hs hmod hBI hBe hpb hLc hLm hLe
    obtain ⟨hXL, -, -, -⟩ := hNB.var hs.is_variety hLc
    have hmonoB : ∀ R ∈ LogRegularModels.normalizedBlowup W M, LogRegularModels.IsMonomialIdeal B L R := by
      intro R hR
      have h := hLm R hR
      unfold LogRegularModels.IsMonomialIdeal LogRegularModels.monomials at h ⊢
      rw [hBe R hR]
      exact h
    have hregL : IsRegularSpace (LogRegularModels.normalizedBlowup (LogRegularModels.normalizedBlowup W M) L) := by
      rw [hLe]
      exact hK'reg
    have hsncL : ∀ R ∈ LogRegularModels.normalizedBlowup (LogRegularModels.normalizedBlowup W M) L,
        LogRegularModels.IsRegularWithNormalCrossings
          (LogRegularModels.pullback (LogRegularModels.normalizedBlowup W M) B) R := by
      intro R hR
      have hR' : R ∈ LogRegularModels.normalizedBlowup W K' := by
        rw [← hLe]
        exact hR
      have h := hK'snc R hR'
      unfold LogRegularModels.IsRegularWithNormalCrossings at h ⊢
      rw [hpb R (isLocal_of_mem_variety hSSP hNVP hXL hR) (normalizedBlowup_over R hR)]
      exact h
    have hz := hL hT K Y I (LogRegularModels.normalizedBlowup W M) B n ξ L hY hI hs hmod hBI hLc hmonoB hregL hsncL
    rw [hLe] at hz
    exact hz
  have zp := key Mp Bp np ξp L₁ hsp hmodp hBIp hBp hpbp h1 h1m h1e
  have zm := key Mm Bm nm ξm L₂ hsm hmodm hBIm hBm hpbm h2 h2m h2e
  have hstep : ∀ {A B : LogRegularModels.Model k K}, ZigzagStep Y I A B → ZigzagStep Y I B A := by
    intro A B h
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
    exact ⟨h₂, h₁, h₄, h₃, h₅.symm⟩
  have hsymm : ∀ {A B : LogRegularModels.Model k K}, Zigzag Y I A B → Zigzag Y I B A := by
    intro A B h
    unfold Zigzag at h ⊢
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hab ih => exact Relation.ReflTransGen.head (hstep hab) ih
  exact Relation.ReflTransGen.trans (Relation.ReflTransGen.trans (hsymm hzp) (hsymm zp))
    (Relation.ReflTransGen.trans zm hzm)

end Desingularization.WeakFactorization.ToroidalFans
