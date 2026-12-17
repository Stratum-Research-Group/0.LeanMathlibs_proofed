import Desingularization.LogResolution.LocallyPrincipalBlowup.PrincipalControlProperties
import Desingularization.SemistableReduction.PositiveCharacteristicResolution.LogBlowupsAndTaylorMaps
import Desingularization.LogResolution.RegularSystemMonomials.StageBlowups.StageNormalizedBlowup
import Desingularization.LogResolution.RegularSystemMonomials.TrivialFrames.TrivialFrameOfStage
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.EmbeddedLocalUniformization
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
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
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.OrthonormalFrames.FramedDatumSupplement
import Desingularization.SemistableReduction.SeriesFamilies.GaussPointSeparationSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.LogResolution.LocallyPrincipalBlowup
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.LogResolution.RegularSystemMonomials
universe u

namespace SumBlowup
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem pow_add_le_pow_of_le_one {R : Subalgebra k K} (I : Submodule R K) (hI : I ≤ 1) (n : ℕ) :
    ∀ m, I ^ (n + m) ≤ I ^ n := by
  intro m; rw [pow_add]; exact mul_le_of_le_one_right' (pow_le_one' hI m)

end SumBlowup

open StageBlowups SumBlowup in
theorem blowupOfPowerSumPreservesControl_of_charP (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] : Desingularization.LogResolution.LocallyPrincipalBlowup.BlowupOfPowerSumPreservesControl k := by
  open Desingularization.LogRegularModels Desingularization.SemistableReduction.SchemeModels in (
  have hC : CoherentIdealProperties k := ChartProperties.idealSheafAxioms k
  have hNV : NormalVarietyProperties k := ChartProperties.normalVarietyProperties k
  have hNB : NormalizedBlowupChartDescription k := ChartProperties.normalizedBlowupChartDescription k
  have hSS : SubalgebraSpectrumProperties k := subalgebraSpectrumProperties k
  have hU : Desingularization.SemistableReduction.HasMonomialChartUniformizationOfTrdegLE k 0 :=
    Desingularization.SemistableReduction.AlgClosedValuedFields.valuedFunctionFieldsTrdegLE_of_hasPolynomialFamily p
      (Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.hasPolynomialFamily_of_notAbhyankar k p) 0
  have hMD := Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.monomialDivisorUnitTimesMonomial k p 0 hU
  have hLBR := Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.logBlowupPointReparametrization k p 0 hU
  have H : Hypotheses k := Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.resolutionHypotheses_of_logRegularChartProperties k p 0 hU
  have hStage := stageNormalizedBlowup k
  intro K _ _ X π σ G N hπ hσc hσp h1 hgood hN hG hGσ l
  have hXn : IsNormalVariety X := hπ.isNormalVariety
  have hπc : IsCoherentIdeal X π := hπ.isCoherentIdeal
  have hXX : IsOpenSubspace X X := ⟨subset_refl _, fun R hR => hNV.pt hXn hR⟩
  have hlc : IsCoherentIdeal X l := (hC.ops ((hC.ops hσc hσc).2.2.1 (2 * N)) hπc).2.1
  have hl1 : OneMemOfOneMem X π l := fun R _ h => IdealSheaves.subset_spanIn R _ (Set.mem_union_right _ h)
  have hS := hStage K X π l hXn hπc hπ.good_of_one_mem hlc hl1
  have hvar := hNB.var hXn hlc
  have hloc : ∀ S ∈ normalizedBlowup X l, IsLocalSubalgebra S := fun S hS =>
    ValuationCenters.isLocalSubalgebra_of_mem hvar.1 hS
  have hdom : ∀ S ∈ normalizedBlowup X l, ∃ R ∈ X, Dominates S R := by
    intro S hS
    obtain ⟨R, hR, -, -, -, -, -, -, hSR⟩ := hS
    exact ⟨R, hR, hSR⟩
  have hLies : LiesOver (normalizedBlowup X l) X := hdom
  have hσR : ∀ R ∈ X, σ R ⊆ R := fun R hR => (hC.at_pt hXX hσc hR).1
  have hlR : ∀ R ∈ G, l R = π R := by
    intro R hRG
    have hR := hG hRG
    have hsub : powIdeal σ (2 * N) R ⊆ π R := by
      refine subset_trans ?_ (hGσ R hRG)
      have hle : Submodule.span R (σ R) ≤ 1 := by
        rw [Submodule.span_le]
        intro x hx
        exact Submodule.mem_one.mpr ⟨⟨x, hσR R hR hx⟩, rfl⟩
      have := SumBlowup.pow_add_le_pow_of_le_one (Submodule.span R (σ R)) hle N N
      rw [two_mul]
      exact this
    show spanIn R (powIdeal σ (2 * N) R ∪ π R) = π R
    rw [Set.union_eq_right.mpr hsub]
    exact (hC.at_pt hXX hπc hR).2.1
  refine ⟨hlc, hl1, hS.1 (hS.2.1 hπ.isPrincipalAt), ?c4, ?c5, ?c6, ?c7, ?c8, ?c9, ?c10⟩
  case c4 =>
    exact ToricResolution.ImageLattices.isIdealSheaf_pullback hC hXn hvar.1 hLies hσc
  case c5 =>
    intro S hS'
    obtain ⟨R, hR, hSR⟩ := hdom S hS'
    obtain ⟨g, hg⟩ := hσp R hR
    refine ⟨g, ?_⟩
    rw [hC.pull_at hXn hR (hloc S hS') hSR, hg]
    exact ExistsLocalization.spanIn_spanIn_singleton hSR.1 g
  case c6 =>
    intro S hS' h
    obtain ⟨hSX, hπ1⟩ := hS.2.2.2.1 S hS' h
    rw [hC.pull_self hXn hσc hSX]
    exact h1 S hSX hπ1
  case c8 =>
    intro R hRG
    have hR := hG hRG
    rw [hNB.of_princ hXn hlc hR]
    obtain ⟨g, hg⟩ := hπ.isPrincipalAt R hR
    exact ⟨g, (hlR R hRG).trans hg⟩
  case c9 =>
    intro R hRG
    have hR := hG hRG
    rw [hC.pull_self hXn hπc hR]
    show (↑(Submodule.span R (pullback X σ R) ^ N) : Set K) ⊆ π R
    rw [hC.pull_self hXn hσc hR]
    exact hGσ R hRG
  case c10 =>
    intro S hS'
    obtain ⟨g, hg⟩ := hvar.2.2.1 S hS'
    obtain ⟨R, hR, hSR⟩ := hdom S hS'
    have e1 := (hC.pull_ops (I := powIdeal σ (2 * N)) (J := π) hXn (hloc S hS') ⟨R, hR, hSR⟩).2.1
    have e2 := (hC.pull_ops (I := σ) (J := σ) hXn (hloc S hS') ⟨R, hR, hSR⟩).2.2 (2 * N)
    refine ⟨g, ?_⟩
    show spanIn S (powIdeal (pullback X σ) (2 * N) S ∪ pullback X π S) = spanIn S {g}
    rw [← e2]
    exact e1.symm.trans hg
  case c7 =>
    intro S hS' hs1
    obtain ⟨R, hR, hSR⟩ := hdom S hS'
    have hσ1 : 1 ∉ σ R := fun h => hs1 (by
      rw [hC.pull_at hXn hR (hloc S hS') hSR]
      exact IdealSheaves.subset_spanIn S _ h)
    have hpullX : ∀ R' ∈ X, pullback X π R' = π R' := fun R' hR' => hC.pull_self hXn hπc hR'
    let F : TorusInvariantPair k K 0 := TorusInvariantPair.mk X _ π hXn
      (TrivialFrames.trivialGrading_isCoveredByInvariantCharts hXn) hπc
      (TrivialFrames.trivialGrading_isInvariantIdeal hπc) hπ.good_of_one_mem
    have hone := (hC.ops hπc hπc).2.2.2.2
    have hpc : IsCoherentIdeal X (pullback X π) :=
      ToricResolution.ImageLattices.isIdealSheaf_pullback hC hXn hXn (fun R' hR' => ⟨R', hR', le_refl _, subset_refl _⟩) hπc
    have hFm : F.IsNormalizedBlowupModel F.X := by
      refine ⟨oneIdeal, ⟨hone, TrivialFrames.trivialGrading_isInvariantIdeal hone, ?_⟩,
        (ToricResolution.PrincipalMonomialIdeals.normalizedBlowup_oneIdeal hNB hSS hXn).symm⟩
      refine MulInvMinorsIdealStableOnRestriction.isCosupportedIn_of_one_mem hSS hNV hXn hone hpc ?_
      intro R' hR' _
      exact one_mem R'
    have hopen := (H.go K 0 F F.X hFm).1
    set V : Model k K := {R' | R' ∈ X ∧ IsLogRegular (pullback X π) R'} with hV
    have hRV : R ∈ V := ⟨hR, by unfold IsLogRegular; rw [hpullX R hR]; exact hgood R hR hσ1⟩
    have hVX : V ⊆ X := fun R' h => h.1
    have hVn : IsNormalVariety V := hNV.openVar K V X hXn hopen ⟨R, hRV⟩
    have hVl : IsCoherentIdeal V l := fun A hA hAV => hlc A hA (hAV.trans hVX)
    have hSV : S ∈ normalizedBlowup V l := by
      rw [(hNB.res hXn hlc hopen).1]
      exact ⟨hS', R, hRV, hSR⟩
    have hcos := MulInvMinorsIdealStableOnRestriction.isCosupportedIn_of_one_mem hSS hNV hXn hσc hπc h1
    have hmono : ∀ R' ∈ V, IsMonomialIdeal (pullback X π) l R' := by
      intro R' hR'
      have hR'X : R' ∈ X := hR'.1
      unfold IsMonomialIdeal monomials
      rw [hpullX R' hR'X]
      obtain ⟨s, hs⟩ := hσp R' hR'X
      obtain ⟨f, hf⟩ := hπ.isPrincipalAt R' hR'X
      have hlat := hC.at_pt hXX hlc hR'X
      have hπsub : π R' ⊆ R' := (hC.at_pt hXX hπc hR'X).1
      have nz : ∀ (J : IdealSheaf k K) (g : K), IsCoherentIdeal X J → J R' = spanIn R' {g} → g ≠ 0 := by
        intro J g hJ hg hg0
        obtain ⟨T, -, ⟨f0, hf0T, hf0⟩, hT⟩ := (hC.at_pt hXX hJ hR'X).2.2
        have h0 : f0 ∈ J R' := hT ▸ IdealSheaves.subset_spanIn R' T hf0T
        rw [hg, hg0] at h0
        obtain ⟨a, ha⟩ := (Submodule.mem_span_singleton (R := ↥R') (M := K)).mp h0
        exact hf0 (by rw [← ha, smul_zero])
      have hpow : powIdeal σ (2 * N) R' = spanIn R' {s ^ (2 * N)} :=
        CubePointLiesOverUniquePoint.powIdeal_eq_span_pow hs (2 * N)
      have hfl : f ∈ l R' := IdealSheaves.subset_spanIn R' _
        (Set.mem_union_right _ (hf ▸ IdealSheaves.subset_spanIn R' {f} rfl))
      have hsl : s ^ (2 * N) ∈ l R' := IdealSheaves.subset_spanIn R' _
        (Set.mem_union_left _ (hpow ▸ IdealSheaves.subset_spanIn R' {s ^ (2 * N)} rfl))
      have hfM : f ∈ l R' ∩ {m | m ∈ R' ∧ m ≠ 0 ∧ π R' ⊆ radical R' {m}} := by
        refine ⟨hfl, hlat.1 hfl, nz π f hπc hf, fun x hx => ⟨hπsub hx, 1, ?_⟩⟩
        rw [pow_one, ← hf]
        exact hx
      have hsM : s ^ (2 * N) ∈ l R' ∩ {m | m ∈ R' ∧ m ≠ 0 ∧ π R' ⊆ radical R' {m}} := by
        refine ⟨hsl, hlat.1 hsl, pow_ne_zero _ (nz σ s hσc hs), fun x hx => ⟨hπsub hx, ?_⟩⟩
        obtain ⟨-, n, hn⟩ := hcos R' hR'X hx
        have hn' : x ^ n ∈ spanIn R' {s} := by
          rw [(hC.at_pt hXX hσc hR'X).2.1, hs] at hn
          exact hn
        obtain ⟨a, ha⟩ := (Submodule.mem_span_singleton (R := ↥R') (M := K)).mp hn'
        refine ⟨n * (2 * N), (Submodule.mem_span_singleton (R := ↥R') (M := K)).mpr ⟨a ^ (2 * N), ?_⟩⟩
        rw [pow_mul x n (2 * N), ← ha, smul_pow]
      apply Set.Subset.antisymm
      · show spanIn R' (powIdeal σ (2 * N) R' ∪ π R') ⊆ _
        refine SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr (Set.union_subset ?_ ?_))
        · intro x hx
          rw [hpow] at hx
          exact (SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr
            (Set.singleton_subset_iff.mpr (Submodule.subset_span hsM)))) hx
        · intro x hx
          rw [hf] at hx
          exact (SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr
            (Set.singleton_subset_iff.mpr (Submodule.subset_span hfM)))) hx
      · calc spanIn R' (l R' ∩ {m | m ∈ R' ∧ m ≠ 0 ∧ π R' ⊆ radical R' {m}}) ⊆ spanIn R' (l R') :=
            SetLike.coe_subset_coe.mpr (Submodule.span_mono Set.inter_subset_left)
          _ = l R' := hlat.2.1
    exact ToricResolution.NormalizedBlowupCharts.good_of_mem_normalizedBlowup hSS hNV hC hNB hMD hLBR hXn hπc hVn
      (fun R' hR' => ⟨R', hR'.1, le_refl _, subset_refl _⟩) (fun R' hR' => hR'.2) hVl hmono hSV)

end Desingularization.LogResolution.LocallyPrincipalBlowup
