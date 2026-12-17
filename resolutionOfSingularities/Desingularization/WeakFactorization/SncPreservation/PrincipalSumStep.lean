import Desingularization.WeakFactorization.SncPreservation.GradedStage.BlowupOfGradedStage
import Desingularization.LogResolution.LocallyPrincipalBlowup.PrincipalSumCases.PowerIdealsOfSums
import Desingularization.SemistableReduction.PositiveCharacteristicResolution.LogBlowupsAndTaylorMaps
import Desingularization.SemistableReduction.PositiveCharacteristicResolution.ResolutionInPositiveCharacteristic
import Desingularization.SemistableReduction.StableCharts.StableChartsInAllAmbients
import Desingularization.SemistableReduction.LocalDominatingModels.NormCalculusOfCubes
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.EmbeddedLocalUniformization
import Desingularization.SemistableReduction.LogChartAlgebra.PrincipalizationByProductIdeals
import Desingularization.LogResolution.RegularSystemMonomials.TrivialFrames.TrivialFrameOfStage
import Desingularization.LogResolution.RegularSystemMonomials.StageBlowups.StageNormalizedBlowup
import Desingularization.LogResolution.RegularSystemMonomials.TransverseCutSteps.TransverseCutFromSteps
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
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.OrthonormalFrames.FramedDatumSupplement
import Desingularization.SemistableReduction.PositiveCharacteristicResolution.LogChartsAndTaylorMapsSupplement
import Desingularization.SemistableReduction.SeriesFamilies.GaussPointSeparationSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.SncPreservation
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.LogResolution.RegularSystemMonomials
universe u

private theorem powIdeal_eq_spanIn_pow_of_eq {k K : Type u} [Field k] [Field K] [Algebra k K]
    {J : LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {m : K}
    (hJ : J R = LogRegularModels.spanIn R {m}) (n : ℕ) :
    powIdeal J n R = LogRegularModels.spanIn R {m ^ n} := by
  have key : ∀ n : ℕ, (Submodule.span (↥R) {m}) ^ n = Submodule.span (↥R) {m ^ n} := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, Submodule.one_eq_span]
    | succ n ih => rw [pow_succ, ih, Submodule.span_mul_span, Set.singleton_mul_singleton, pow_succ]
  unfold powIdeal LogRegularModels.spanIn at *
  rw [hJ, Submodule.span_eq, key]

private theorem pow_mem_monomials_of_generator {k K : Type u} [Field k] [Field K] [Algebra k K]
    {π J : LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {g : K}
    (hJ : J R = LogRegularModels.spanIn R {g}) (hJR : J R ⊆ (R : Set K)) (hne : ∃ f ∈ J R, f ≠ 0)
    (hrad : π R ⊆ LogRegularModels.radical R (J R)) (e : ℕ) :
    g ^ e ∈ LogRegularModels.monomials π R := by
  have hgJ : g ∈ J R := by rw [hJ]; exact Submodule.subset_span rfl
  have hg0 : g ≠ 0 := by
    rintro rfl
    obtain ⟨f, hf, hf0⟩ := hne
    rw [hJ] at hf
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hf
    exact hf0 (by rw [← hr, smul_zero])
  refine ⟨Subalgebra.pow_mem R (hJR hgJ) e, pow_ne_zero e hg0, ?_⟩
  intro x hx
  obtain ⟨hxR, n, hn⟩ := hrad hx
  refine ⟨hxR, n * e, ?_⟩
  have hn' : x ^ n ∈ Submodule.span (↥R) {g} := by
    have : LogRegularModels.spanIn R (J R) = LogRegularModels.spanIn R {g} := by
      rw [hJ]; unfold LogRegularModels.spanIn; rw [Submodule.span_eq]
    rw [this] at hn
    exact hn
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hn'
  refine Submodule.mem_span_singleton.mpr ⟨r ^ e, ?_⟩
  rw [pow_mul, ← hr, smul_pow]

open Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions Desingularization.LogResolution.LocallyPrincipalBlowup.PrincipalSumCases in
theorem goodnessStepOfPrincipalSum (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] : GoodnessStepOfPrincipalSum k := by
  intro K _ _ j G X π σ Gs N h hσcoh hσinv hσprinc hσone hσgood hN hGsX hGs hsum
  have hU := SemistableReduction.strong_embedded_local_uniformization k p 0
  have NVP := varietyProperties k p 0 hU
  have CIP := idealSheaf_properties k p 0 hU
  have NBP := normalizedBlowupProperties k p 0 hU
  have NBCD := normalizedBlowup_basic_properties k p 0 hU
  have ICP := integralClosure_properties k p 0 hU
  have IVO := isVariety_of_isOpen k p 0 hU
  have SSP := chartSpectrum_properties k p 0 hU
  have MDU := monomialDivisorUnitTimesMonomial k p 0 hU
  have LBR := logBlowupPointReparametrization k p 0 hU
  have ESS := existsStableSncModel k p 0 hU
  have EPL := exists_pow_ideal_le k p 0 hU
  have hX : LogRegularModels.IsNormalVariety X := h.stage.isNormalVariety
  have hπcoh : LogRegularModels.IsCoherentIdeal X π := h.stage.isCoherentIdeal
  have hπprinc := h.stage.isPrincipalAt
  have hπinv : G.IsInvariantIdeal X π := h.invariant_ideal
  obtain ⟨ch, -, hch⟩ := h.exists_chain
  let B : LocalizedFrame k := { K := K, j := j, F := h.frame, c := ch, pp := h.pullback_principal }
  have hStable : ∀ J, B.IsStable J ↔ LogRegularModels.IsCoherentIdeal X J ∧ G.IsInvariantIdeal X J ∧
      OneMemOfOneMem X π J := hch
  have hSee : B.ExistsIdealSeeingOnRegion :=
    SemistableReduction.LocalRefinement.ResolutionTheorems.localRefinementUpToDim
      SemistableReduction.FormalFlows.existsStableChartAdaptedToAxesInAllAmbients k p B.effectiveDim B le_rfl
  have hρcoh : LogRegularModels.IsCoherentIdeal X (powIdeal σ (2 * N)) := (CIP.ops hσcoh hσcoh).2.2.1 _
  have hρinv : G.IsInvariantIdeal X (powIdeal σ (2 * N)) := (CIP.ops_inv hσcoh hσinv hσinv).2.2.1 _
  have hρone : OneMemOfOneMem X π (powIdeal σ (2 * N)) := fun R hR h1 => one_mem_powIdeal (hσone R hR h1) _
  have hρprinc : ∀ R ∈ X, IsPrincipalAt (powIdeal σ (2 * N)) R := fun R hR => isPrincipalAt_powIdeal (hσprinc R hR) _
  obtain ⟨a, ha, hasnc, hamono⟩ := ESS B σ (powIdeal σ (2 * N)) hSee ((hStable σ).2 ⟨hσcoh, hσinv, hσone⟩)
    ⟨(hStable _).2 ⟨hρcoh, hρinv, hρone⟩, hρprinc⟩
    (fun R hR h1 => ⟨hσgood R hR (fun h' => h1 (one_mem_powIdeal h' _)), hσprinc R hR⟩)
  obtain ⟨hacoh, hainv, haone⟩ := (hStable a).1 ha
  obtain ⟨M₀, hM₀⟩ := EPL K j h.frame a (h.isAdmissibleIdeal hacoh hainv haone)
  have hpowa : ∀ R ∈ X, powIdeal π M₀ R ⊆ a R := fun R hR => hM₀ M₀ le_rfl R hR
  have hXopen : LogRegularModels.IsOpenSubspace X X :=
    LogResolution.RegularSystemMonomials.StageBlowups.isOpenSubspace_self NVP hX
  have hπc : LogRegularModels.IsCoherentIdeal X (powIdeal π (2 * M₀ + 1)) := (CIP.ops hπcoh hπcoh).2.2.1 _
  have hσc : LogRegularModels.IsCoherentIdeal X (powIdeal σ ((2 * M₀ + 1) * N)) := (CIP.ops hσcoh hσcoh).2.2.1 _
  have hmulc : LogRegularModels.IsCoherentIdeal X (mulIdeal a (powIdeal σ ((2 * M₀ + 1) * N))) :=
    (CIP.ops hacoh hσc).1
  have hIcoh : LogRegularModels.IsCoherentIdeal X
      (addIdeal (powIdeal π (2 * M₀ + 1)) (mulIdeal a (powIdeal σ ((2 * M₀ + 1) * N)))) :=
    (CIP.ops hπc hmulc).2.1
  have hπci : G.IsInvariantIdeal X (powIdeal π (2 * M₀ + 1)) := (CIP.ops_inv hπcoh hπinv hπinv).2.2.1 _
  have hσci : G.IsInvariantIdeal X (powIdeal σ ((2 * M₀ + 1) * N)) := (CIP.ops_inv hσcoh hσinv hσinv).2.2.1 _
  have hmuli : G.IsInvariantIdeal X (mulIdeal a (powIdeal σ ((2 * M₀ + 1) * N))) :=
    (CIP.ops_inv hacoh hainv hσci).1
  have hIinv : G.IsInvariantIdeal X
      (addIdeal (powIdeal π (2 * M₀ + 1)) (mulIdeal a (powIdeal σ ((2 * M₀ + 1) * N)))) :=
    (CIP.ops_inv hπc hπci hmuli).2.1
  have hIone : OneMemOfOneMem X π
      (addIdeal (powIdeal π (2 * M₀ + 1)) (mulIdeal a (powIdeal σ ((2 * M₀ + 1) * N)))) :=
    fun R hR h1 => Submodule.subset_span (Or.inl (one_mem_powIdeal h1 _))
  refine ⟨_, hIcoh, hIinv, hIone, ?_, ?_⟩
  · intro R' hR'
    obtain ⟨R, hRX, -, -, -, -, -, -, hdom⟩ := id hR'
    have hloc := LogResolution.RegularSystemMonomials.StageBlowups.isLocalSubalgebra_of_mem SSP NVP hX hRX
    obtain ⟨g', hg'⟩ := hsum R hRX
    have hπspan : LogRegularModels.spanIn R (π R) = π R := (CIP.at_pt hXopen hπcoh hRX).2.1
    have restr : ∀ {V : LogRegularModels.Model k K} {J : LogRegularModels.IdealSheaf k K}, V ⊆ X →
        LogRegularModels.IsCoherentIdeal X J → LogRegularModels.IsCoherentIdeal V J :=
      fun hVX hJ A hA hAV => hJ A hA (hAV.trans hVX)
    rcases subset_or_subset_of_spanIn_union_principal hloc (spanIn_powIdeal (J := σ) (R := R) (2 * N)) hπspan hg'
      with hρπ | hπρ
    · 
      let V : LogRegularModels.Model k K := {R₀ | R₀ ∈ X ∧ powIdeal σ (2 * N) R₀ ⊆ π R₀}
      have hVopen : LogRegularModels.IsOpenSubspace V X := (CIP.le_open hXopen hρcoh hπcoh).1
      have hV : LogRegularModels.IsNormalVariety V := IVO K V X hX hVopen ⟨R, hRX, hρπ⟩
      have hācoh : LogRegularModels.IsCoherentIdeal X (SemistableReduction.BirationalAlgebra.integralClosureIdeal a) :=
        ICP.idl hacoh
      have hJ'coh : LogRegularModels.IsCoherentIdeal X (addIdeal (powIdeal π (2 * M₀ + 1))
          (mulIdeal (SemistableReduction.BirationalAlgebra.integralClosureIdeal a) (powIdeal σ ((2 * M₀ + 1) * N)))) :=
        (CIP.ops hπc (CIP.ops hācoh hσc).1).2.1
      have hicl : ∀ R₀ ∈ V, LogRegularModels.integralClosureIdeal R₀ ((addIdeal (powIdeal π (2 * M₀ + 1)) (mulIdeal a (powIdeal σ ((2 * M₀ + 1) * N)))) R₀) =
          LogRegularModels.integralClosureIdeal R₀ ((addIdeal (powIdeal π (2 * M₀ + 1))
          (mulIdeal (SemistableReduction.BirationalAlgebra.integralClosureIdeal a) (powIdeal σ ((2 * M₀ + 1) * N)))) R₀) := by
        intro R₀ h0
        obtain ⟨m, hm⟩ := hπprinc R₀ h0.1
        obtain ⟨g, hg⟩ := hσprinc R₀ h0.1
        have hP := powIdeal_eq_spanIn_pow_of_eq hm (2 * M₀ + 1)
        have hC := powIdeal_eq_spanIn_pow_of_eq hg ((2 * M₀ + 1) * N)
        have hA : LogRegularModels.integralClosureIdeal R₀ (a R₀) = LogRegularModels.spanIn R₀
            (LogRegularModels.integralClosureIdeal R₀ (a R₀) ∩ LogRegularModels.monomials π R₀) :=
          hamono R₀ h0.1 h0.2
        have hcc : LogRegularModels.integralClosureIdeal R₀ (LogRegularModels.integralClosureIdeal R₀ (a R₀)) =
            LogRegularModels.integralClosureIdeal R₀ (a R₀) := ICP.span.2.2.2
        have hĀ : LogRegularModels.integralClosureIdeal R₀ (LogRegularModels.integralClosureIdeal R₀ (a R₀)) =
            LogRegularModels.spanIn R₀ (LogRegularModels.integralClosureIdeal R₀
              (LogRegularModels.integralClosureIdeal R₀ (a R₀)) ∩ LogRegularModels.monomials π R₀) := by
          rw [hcc]; exact hA
        have e1 := integralClosure_spanIn_union_of_monomial ICP hP hC hA
        have e2 := integralClosure_spanIn_union_of_monomial ICP hP hC hĀ
        rw [hcc] at e2
        exact e1.trans e2.symm
      have h1 : R' ∈ LogRegularModels.normalizedBlowup V (addIdeal (powIdeal π (2 * M₀ + 1)) (mulIdeal a (powIdeal σ ((2 * M₀ + 1) * N)))) := by
        rw [(NBCD.res hX hIcoh hVopen).1]; exact ⟨hR', R, ⟨hRX, hρπ⟩, hdom⟩
      rw [NBP.icl hV (restr hVopen.1 hIcoh) (restr hVopen.1 hJ'coh) hicl] at h1
      refine ToricResolution.NormalizedBlowupCharts.good_of_mem_normalizedBlowup SSP NVP CIP NBCD MDU LBR hX hπcoh hV
        (fun R₀ h0 => ⟨R₀, h0.1, le_rfl, subset_rfl⟩) ?_ (restr hVopen.1 hJ'coh) ?_ h1
      · intro R₀ h0
        rw [LogResolution.LocallyPrincipalBlowup.PrincipalSumCases.isLogRegular_congr (CIP.pull_self hX hπcoh h0.1)]
        by_cases h1σ : (1 : K) ∈ σ R₀
        · exact h.stage.good_of_one_mem R₀ h0.1 (h0.2 (one_mem_powIdeal h1σ _))
        · exact hσgood R₀ h0.1 h1σ
      · intro R₀ h0
        show _ = LogRegularModels.spanIn R₀ (_ ∩ LogRegularModels.monomials (LogRegularModels.pullback X π) R₀)
        rw [monomials_congr (CIP.pull_self hX hπcoh h0.1)]
        obtain ⟨m, hm⟩ := hπprinc R₀ h0.1
        obtain ⟨g, hg⟩ := hσprinc R₀ h0.1
        have hP := powIdeal_eq_spanIn_pow_of_eq hm (2 * M₀ + 1)
        have hC := powIdeal_eq_spanIn_pow_of_eq hg ((2 * M₀ + 1) * N)
        have hπR : π R₀ ⊆ (R₀ : Set K) := (CIP.at_pt hXopen hπcoh h0.1).1
        have hσR : σ R₀ ⊆ (R₀ : Set K) := (CIP.at_pt hXopen hσcoh h0.1).1
        have hπne : ∃ f ∈ π R₀, f ≠ 0 := by
          obtain ⟨T, -, ⟨f, hfT, hf0⟩, hT⟩ := (CIP.at_pt hXopen hπcoh h0.1).2.2
          exact ⟨f, hT ▸ Submodule.subset_span hfT, hf0⟩
        have hσne : ∃ f ∈ σ R₀, f ≠ 0 := by
          obtain ⟨T, -, ⟨f, hfT, hf0⟩, hT⟩ := (CIP.at_pt hXopen hσcoh h0.1).2.2
          exact ⟨f, hT ▸ Submodule.subset_span hfT, hf0⟩
        have hmono_m : m ^ (2 * M₀ + 1) ∈ LogRegularModels.monomials π R₀ :=
          pow_mem_monomials_of_generator hm hπR hπne
            (fun x hx => ⟨hπR hx, 1, by rw [pow_one]; exact Submodule.subset_span hx⟩) _
        have hcos : π R₀ ⊆ LogRegularModels.radical R₀ (σ R₀) := by
          have h3 : LogRegularModels.pullback X π R₀ ⊆ LogRegularModels.radical R₀ (σ R₀) :=
            (h.isAdmissibleIdeal hσcoh hσinv hσone).2.2 R₀ h0.1
          rwa [CIP.pull_self hX hπcoh h0.1] at h3
        have hmono_g : g ^ ((2 * M₀ + 1) * N) ∈ LogRegularModels.monomials π R₀ :=
          pow_mem_monomials_of_generator hg hσR hσne hcos _
        have hĀ : (SemistableReduction.BirationalAlgebra.integralClosureIdeal a) R₀ = LogRegularModels.spanIn R₀
            ((SemistableReduction.BirationalAlgebra.integralClosureIdeal a) R₀ ∩ LogRegularModels.monomials π R₀) :=
          hamono R₀ h0.1 h0.2
        set J' := addIdeal (powIdeal π (2 * M₀ + 1))
          (mulIdeal (SemistableReduction.BirationalAlgebra.integralClosureIdeal a) (powIdeal σ ((2 * M₀ + 1) * N)))
          with hJ'
        set T := J' R₀ ∩ LogRegularModels.monomials π R₀ with hT
        have hsub : ∀ f ∈ (powIdeal π (2 * M₀ + 1)) R₀ ∪
            (mulIdeal (SemistableReduction.BirationalAlgebra.integralClosureIdeal a) (powIdeal σ ((2 * M₀ + 1) * N))) R₀,
            f ∈ Submodule.span (↥R₀) T := by
          rintro f (hf | hf)
          · rw [hP] at hf
            obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hf
            apply Submodule.smul_mem
            apply Submodule.subset_span
            refine ⟨Submodule.subset_span (Or.inl ?_), hmono_m⟩
            rw [hP]; exact Submodule.mem_span_singleton_self _
          · have hle : Submodule.span (↥R₀) {f | ∃ x ∈ (SemistableReduction.BirationalAlgebra.integralClosureIdeal a) R₀,
                ∃ y ∈ (powIdeal σ ((2 * M₀ + 1) * N)) R₀, f = x * y} ≤ Submodule.span (↥R₀) T := by
              rw [Submodule.span_le]
              rintro _ ⟨x, hx, y, hy, rfl⟩
              have hy' := hy
              rw [hC] at hy'
              obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hy'
              rw [hĀ] at hx
              have key : x * g ^ ((2 * M₀ + 1) * N) ∈ Submodule.span (↥R₀) T := by
                induction hx using Submodule.span_induction with
                | mem μ hμ =>
                  apply Submodule.subset_span
                  refine ⟨Submodule.subset_span (Or.inr (Submodule.subset_span ⟨μ, hμ.1, _, ?_, rfl⟩)),
                    LogResolution.LocallyPrincipalBlowup.PrincipalSumCases.mul_mem_monomials hμ.2 hmono_g⟩
                  rw [hC]; exact Submodule.mem_span_singleton_self _
                | zero => rw [zero_mul]; exact Submodule.zero_mem _
                | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
                | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx
              show x * (s • g ^ ((2 * M₀ + 1) * N)) ∈ (Submodule.span (↥R₀) T : Set K)
              rw [mul_smul_comm]; exact Submodule.smul_mem _ s key
            exact hle hf
        apply Set.Subset.antisymm
        · intro f hf
          have hle : Submodule.span (↥R₀) ((powIdeal π (2 * M₀ + 1)) R₀ ∪
              (mulIdeal (SemistableReduction.BirationalAlgebra.integralClosureIdeal a) (powIdeal σ ((2 * M₀ + 1) * N))) R₀)
              ≤ Submodule.span (↥R₀) T := Submodule.span_le.mpr hsub
          exact hle hf
        · intro f hf
          have hle : Submodule.span (↥R₀) T ≤ Submodule.span (↥R₀) (J' R₀) := Submodule.span_mono Set.inter_subset_left
          have h2 : LogRegularModels.spanIn R₀ (J' R₀) = J' R₀ :=
            LogResolution.LocallyPrincipalBlowup.PrincipalSumCases.spanIn_spanIn _
          rw [← h2]; exact hle hf
    · 
      let V : LogRegularModels.Model k K := {R₀ | R₀ ∈ X ∧ π R₀ ⊆ powIdeal σ (2 * N) R₀}
      have hVopen : LogRegularModels.IsOpenSubspace V X := (CIP.le_open hXopen hπcoh hρcoh).1
      have hV : LogRegularModels.IsNormalVariety V := IVO K V X hX hVopen ⟨R, hRX, hπρ⟩
      have hcong : ∀ R₀ ∈ V, (addIdeal (powIdeal π (2 * M₀ + 1)) (mulIdeal a (powIdeal σ ((2 * M₀ + 1) * N)))) R₀ = mulIdeal a (powIdeal σ ((2 * M₀ + 1) * N)) R₀ :=
        fun R₀ h0 => addIdeal_pow_mulIdeal_eq_mulIdeal_of_pow_le (CIP.at_pt hXopen hσcoh h0.1).1 h0.2
          (hpowa R₀ h0.1)
      have h1 : R' ∈ LogRegularModels.normalizedBlowup V (addIdeal (powIdeal π (2 * M₀ + 1)) (mulIdeal a (powIdeal σ ((2 * M₀ + 1) * N)))) := by
        rw [(NBCD.res hX hIcoh hVopen).1]; exact ⟨hR', R, ⟨hRX, hπρ⟩, hdom⟩
      rw [NBCD.congr hcong, (NBP.mul hV (restr hVopen.1 hacoh) (restr hVopen.1 hσc)).1] at h1
      have hvar := NBCD.var hV (restr hVopen.1 hacoh)
      have hlies : SemistableReduction.BirationalAlgebra.LiesOver (LogRegularModels.normalizedBlowup V a) V := by
        intro S hS
        obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hS
        exact ⟨R₀, hR₀, hd⟩
      have hprinc : ∀ S ∈ LogRegularModels.normalizedBlowup V a,
          IsPrincipalAt (LogRegularModels.pullback V (powIdeal σ ((2 * M₀ + 1) * N))) S := by
        intro S hS
        obtain ⟨R₀, hR₀V, hd⟩ := hlies S hS
        have hSloc := LogResolution.RegularSystemMonomials.StageBlowups.isLocalSubalgebra_of_mem SSP NVP hvar.1 hS
        obtain ⟨g₀, hg₀⟩ := isPrincipalAt_powIdeal (hσprinc R₀ (hVopen.1 hR₀V)) ((2 * M₀ + 1) * N)
        refine ⟨g₀, ?_⟩
        rw [CIP.pull_at hV hR₀V hSloc hd, hg₀, ToricResolution.PrincipalMonomialIdeals.spanIn_spanIn_of_le hd.1]
      have hself := NormalizedBlowupComp.normalizedBlowup_eq_self_of_isPrincipalAt NVP NBCD hvar.1
        (CIP.pull_idl hV (LogResolution.RegularSystemMonomials.StageBlowups.isOpenSubspace_self NVP hvar.1) hlies
          (restr hVopen.1 hσc)).1 hprinc
      rw [hself, (NBCD.res hX hacoh hVopen).1] at h1
      exact SemistableReduction.SingularLocusIdeals.NormalCrossingsModels.isLogRegular_of_isRegularWithNormalCrossings
        (hasnc R' h1.1).1
  · intro R hRG
    have hRX := hGsX hRG
    have hsub : a R ⊆ (R : Set K) := (CIP.at_pt hXopen hacoh hRX).1
    have heq := addIdeal_pow_mulIdeal_eq_of_pow_le (c := 2 * M₀ + 1) hsub (hGs R hRG)
    exact (NBCD.of_princ hX hIcoh hRX).2
      ((isPrincipalAt_congr heq).2 (isPrincipalAt_powIdeal (hπprinc R hRX) _))

end Desingularization.WeakFactorization.SncPreservation
