import Desingularization.WeakFactorization.SncPreservation.PrincipalizationStep
import Desingularization.LogResolution.LocallyPrincipalBlowup.PowerSumControl
import Desingularization.LogResolution.RegularSystemMonomials.BlowupComposition.ClosedUnderComposition
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBoundsSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationReductionsSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.ProductChartsSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.RankTrdegHenselizationSupplement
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
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.OrthonormalFrames.FramedDatumSupplement
import Desingularization.SemistableReduction.PositiveCharacteristicResolution.LogChartsAndTaylorMapsSupplement
import Desingularization.SemistableReduction.SeriesFamilies.GaussPointSeparationSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.SncPreservation
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.LogResolution.RegularSystemMonomials Desingularization.LogResolution.LocallyPrincipalBlowup

universe u

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

private theorem pullback_pullback_eq_of_mem_normalizedBlowup {X : _root_.Desingularization.LogRegularModels.Model k K}
    (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) (π l I' : _root_.Desingularization.LogRegularModels.IdealSheaf k K) {R : Subalgebra k K}
    (hR : R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (_root_.Desingularization.LogRegularModels.normalizedBlowup X l) I') :
    _root_.Desingularization.LogRegularModels.pullback (_root_.Desingularization.LogRegularModels.normalizedBlowup X l) (_root_.Desingularization.LogRegularModels.pullback X π) R =
      _root_.Desingularization.LogRegularModels.pullback X π R := by
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  obtain ⟨hRloc, R₁, hR₁, hRR₁⟩ :=
    Desingularization.LogResolution.RegularSystemMonomials.BlowupComposition.isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup hB hR
  obtain ⟨-, R₀, hR₀, hR₁R₀⟩ :=
    Desingularization.LogResolution.RegularSystemMonomials.BlowupComposition.isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup hB hR₁
  obtain ⟨O, hO, hOR⟩ := Desingularization.SemistableReduction.SchemeModels.ValuationCenters.exists_valuation_dominates hRloc
  have dtrans : ∀ {A B C : Subalgebra k K}, _root_.Desingularization.LogRegularModels.Dominates A B →
      _root_.Desingularization.LogRegularModels.Dominates B C → _root_.Desingularization.LogRegularModels.Dominates A C :=
    fun h1 h2 => ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
  unfold _root_.Desingularization.LogRegularModels.pullback _root_.Desingularization.LogRegularModels.spanIn
  apply Set.Subset.antisymm
  · rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro f ⟨S, hS, hRS, hf⟩
    rw [SetLike.mem_coe] at hf ⊢
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨P, hP, hSP, hxP⟩ := hx
      exact Submodule.subset_span ⟨P, hP, dtrans hRS hSP, hxP⟩
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      have h := Submodule.smul_mem _ (⟨(a : K), hRS.1 a.2⟩ : ↥R) hx
      exact h
  · rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro g ⟨P, hP, hRP, hg⟩
    have hPeq : P = R₀ := hX.2 P hP R₀ hR₀ O hO (dtrans hOR hRP) (dtrans hOR (dtrans hRR₁ hR₁R₀))
    subst hPeq
    exact Submodule.subset_span ⟨R₁, hR₁, hRR₁, Submodule.subset_span ⟨P, hP, hR₁R₀, hg⟩⟩

private theorem isOpenSubspace_self_of_isNormalVariety {W : _root_.Desingularization.LogRegularModels.Model k K}
    (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) : _root_.Desingularization.LogRegularModels.IsOpenSubspace W W := by
  obtain ⟨⟨s, -, -, hs, hWs⟩, -⟩ := hW
  refine ⟨subset_rfl, fun R hR => ?_⟩
  have hR' := hR
  rw [hWs] at hR'
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.mp hR'
  exact ⟨A, hs A hA, hRA, hWs ▸ Set.subset_biUnion_of_mem hA⟩

private theorem liesOver_normalizedBlowup (W : _root_.Desingularization.LogRegularModels.Model k K) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k K) :
    Desingularization.SemistableReduction.BirationalAlgebra.LiesOver (_root_.Desingularization.LogRegularModels.normalizedBlowup W J) W := fun _ hR =>
  (Desingularization.LogResolution.RegularSystemMonomials.BlowupComposition.isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup
    (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) hR).2

private theorem addIdeal_comm (a b : _root_.Desingularization.LogRegularModels.IdealSheaf k K) :
    Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.addIdeal a b =
      Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.addIdeal b a := by
  funext R
  unfold Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.addIdeal
  rw [Set.union_comm]

theorem exists_single_blowup_of_two_blowups {j : ℕ} {G : _root_.Desingularization.LogRegularModels.TorusGrading k K j} {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hSt : GradedStage G X π) {l I' : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (hl : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X l) (hli : G.IsInvariantIdeal X l) (hlo : Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem X π l) (hI' : _root_.Desingularization.LogRegularModels.IsCoherentIdeal (_root_.Desingularization.LogRegularModels.normalizedBlowup X l) I')
    (hI'i : G.IsInvariantIdeal (_root_.Desingularization.LogRegularModels.normalizedBlowup X l) I') (hI'o : Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem (_root_.Desingularization.LogRegularModels.normalizedBlowup X l) (_root_.Desingularization.LogRegularModels.pullback X π) I') :
    ∃ J, _root_.Desingularization.LogRegularModels.IsCoherentIdeal X J ∧ G.IsInvariantIdeal X J ∧ Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem X π J ∧ _root_.Desingularization.LogRegularModels.normalizedBlowup X J = _root_.Desingularization.LogRegularModels.normalizedBlowup (_root_.Desingularization.LogRegularModels.normalizedBlowup X l) I' := by
  obtain ⟨c, hcM, hc⟩ := hSt.exists_chain
  have hBCS : Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.BlowupCompositionStable k :=
    Desingularization.SemistableReduction.BirationalAlgebra.blowupCompositionStable k
      (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k)
      (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k)
      (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k)
      (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.integralClosureAxioms k)
      (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k)
      (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupProperties k)
      (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.closureExtensionProperties k)
      (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupComp k)
      (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupModelProperties k)
      (Desingularization.SemistableReduction.BallFamilies.FamilyAxioms.coeffSpanProperties k)
  
  let c' : Desingularization.SemistableReduction.BallPresentations.PresentationChain hSt.frame
      (_root_.Desingularization.LogRegularModels.normalizedBlowup hSt.frame.X l) :=
    Desingularization.SemistableReduction.BallPresentations.PresentationChain.mk c.tor c.isTor []
      (by simp) (by simp) (by simp) List.Pairwise.nil (by simp)
  have hcl : c.IsStable hSt.frame.X l := (hc l).2 ⟨hl, hli, hlo⟩
  have hSt' := hSt.blowup hl hli hlo
  have hadm := hSt'.isAdmissibleIdeal hI' hI'i hI'o
  have hc'I : c'.IsStable (_root_.Desingularization.LogRegularModels.normalizedBlowup hSt.frame.X l) I' := by
    refine ⟨⟨hI', hI'i, ?_⟩, by simp [c']⟩
    intro R hR f hf
    apply hadm.2.2 R hR
    exact Desingularization.SemistableReduction.SchemeModels.AffineCharts.mem_spanIn_of_mem
      ⟨R, hR, Desingularization.LogResolution.BirationalAlgebra.LocalSubrings.dominates_refl R, hf⟩
  obtain ⟨J, d, hJs, hJe, -⟩ := hBCS K j hSt.frame c l c' I' hcl (by rw [hcM]; exact List.Forall₂.nil) hc'I
  obtain ⟨h1, h2, h3⟩ := (hc J).1 hJs
  exact ⟨J, h1, h2, h3, hJe⟩

end

theorem goodnessStep_of_principalSum (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (hL2 : GoodnessStepOfPrincipalSum k) :
    GoodnessStep k := by
  intro K _ _ j G X π σ Gs N hSt hσc hσi hσp hσo hσlog hN hGs hpow
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have hG := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.gradingProperties k
  have hV := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k
  obtain ⟨hl, hlo, hPS, hσ1c, hσ1p, hσ1o, hσ1log, hGs1, hpow1, hsum1⟩ :=
    Desingularization.LogResolution.LocallyPrincipalBlowup.blowupOfPowerSumPreservesControl_of_charP k p K X π σ Gs N
      hSt.stage hσc hσp hσo hσlog hN hGs hpow
  have hli : G.IsInvariantIdeal X (addIdeal (powIdeal σ (2 * N)) π) := by
    have hpow := (Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.isInvariantIdeal_mulIdeal_addIdeal_powIdeal
      k hB hG hV hσc hσi hσi).2.2.1 (2 * N)
    have hsum := (Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.isInvariantIdeal_mulIdeal_addIdeal_powIdeal
      k hB hG hV hSt.stage.isCoherentIdeal hSt.invariant_ideal hpow).2.1
    rwa [addIdeal_comm] at hsum
  have hSt1 := hSt.blowup hl hli hlo
  have hσ1i : G.IsInvariantIdeal (_root_.Desingularization.LogRegularModels.normalizedBlowup X (addIdeal (powIdeal σ (2 * N)) π))
      (_root_.Desingularization.LogRegularModels.pullback X σ) :=
    (Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.isIdealSheaf_pull_of_liesOver hB hG hV
      hSt.stage.isNormalVariety (isOpenSubspace_self_of_isNormalVariety hPS.isNormalVariety)
      (liesOver_normalizedBlowup X _) hσc).2.2 G hSt.invariant_space hSt1.invariant_space hσi
  obtain ⟨I', hI'c, hI'i, hI'o, hlog, hGsI⟩ :=
    hL2 K j G _ _ _ Gs N hSt1 hσ1c hσ1i hσ1p hσ1o hσ1log hN hGs1 hpow1 hsum1
  obtain ⟨J, hJc, hJi, hJo, hJe⟩ := exists_single_blowup_of_two_blowups hSt hl hli hlo hI'c hI'i hI'o
  refine ⟨J, hJc, hJi, hJo, ?_, ?_⟩
  · intro R hR
    rw [hJe] at hR
    have h := hlog R hR
    unfold _root_.Desingularization.LogRegularModels.IsLogRegular at h ⊢
    rwa [pullback_pullback_eq_of_mem_normalizedBlowup hSt.stage.isNormalVariety π _ I' hR] at h
  · rw [hJe]
    exact hGsI

theorem goodAfterBlowupKeepingSnc_of_principalSum (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (hL2 : GoodnessStepOfPrincipalSum k) :
    GoodAfterBlowupKeepingSnc k := by
  intro K _ _ j G X π hSt
  obtain ⟨I₁, σ, N, hI₁c, hI₁i, hI₁o, hSt1, hσc, hσi, hσp, hσo, hσlog, hN, hsnc⟩ :=
    principalizationStep k p K j G X π hSt
  let Gs : Set (Subalgebra k K) :=
    {R | R ∈ X ∧ _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings π R}
  obtain ⟨I', hI'c, hI'i, hI'o, hlog, hGsI⟩ :=
    goodnessStep_of_principalSum k p hL2 K j G _ _ σ Gs N hSt1 hσc hσi hσp hσo hσlog hN
      (fun R hR => (hsnc R hR.1 hR.2).1) (fun R hR => (hsnc R hR.1 hR.2).2)
  obtain ⟨J, hJc, hJi, hJo, hJe⟩ := exists_single_blowup_of_two_blowups hSt hI₁c hI₁i hI₁o hI'c hI'i hI'o
  refine ⟨J, hJc, hJi, hJo, ?_, ?_⟩
  · intro R hR
    rw [hJe] at hR
    have h := hlog R hR
    unfold _root_.Desingularization.LogRegularModels.IsLogRegular at h ⊢
    rwa [pullback_pullback_eq_of_mem_normalizedBlowup hSt.stage.isNormalVariety π _ I' hR] at h
  · intro R hR hsncR
    rw [hJe]
    exact hGsI ⟨hR, hsncR⟩

end Desingularization.WeakFactorization.SncPreservation
