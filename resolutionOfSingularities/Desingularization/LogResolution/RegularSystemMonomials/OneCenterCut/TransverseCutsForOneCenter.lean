import Desingularization.LogResolution.RegularSystemMonomials.PrincipalStages
import Desingularization.LogResolution.RegularSystemMonomials.EmbeddedResolutionOfModel
import Desingularization.LogResolution.RegularSystemMonomials.Transversalization
import Desingularization.SemistableReduction.SncBlowups.SncLogCoordinatesNormal
import Desingularization.SemistableReduction.SncBlowups.SncLogCoordinatesOfNormal
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalProperties
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.SemistableReduction.LogChartAlgebra.TrivialLogBlowup
import Desingularization.SemistableReduction.SeriesFamilies.TranscendenceDegreeRank
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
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
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.LogResolution.RegularSystemMonomials
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals
universe u

namespace OneCenterCut
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem logCoord_r_eq_zero_of_one_mem {R : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (hS : Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord C) (h1 : (1 : K) ∈ πR) :
    C.r = 0 := by
  classical
  obtain ⟨a₀, ha₀, hdom, hrad⟩ := C.bdry
  have h1R : (1 : K) ∈ _root_.Desingularization.LogRegularModels.radical R πR :=
    ⟨R.one_mem, 1, by rw [pow_one]; exact Submodule.subset_span h1⟩
  rw [hrad] at h1R
  have ha0 : a₀ = 0 := by
    by_contra hne
    have hm : ((∏ i, C.e i ^ a₀ i : Kˣ) : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
      rw [C.maxl]
      exact Submodule.subset_span (Or.inl ⟨a₀, ha₀, hne, rfl⟩)
    obtain ⟨-, N, hN⟩ := h1R
    rw [one_pow] at hN
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hN
    rw [Subalgebra.smul_def, smul_eq_mul] at hb
    apply hm.2
    refine ⟨hm.1, Units.ne_zero _, ?_⟩
    rw [inv_eq_of_mul_eq_one_left hb]
    exact b.2
  by_contra hr
  have hpos : 0 < C.r := Nat.pos_of_ne_zero hr
  have ha : (Pi.single (⟨0, hpos⟩ : Fin C.r) 1 : Fin C.r → ℤ) ∈ C.Q :=
    (hS _).2 (fun j => by rw [Pi.single_apply]; split_ifs <;> norm_num)
  obtain ⟨n, hn⟩ := hdom _ ha
  rw [ha0, smul_zero, zero_sub] at hn
  have hneg := (hS _).1 hn ⟨0, hpos⟩
  simp at hneg

theorem coeff_zero_ofFun {σ : Type} (g : (σ →₀ ℕ) → K) :
    MvPowerSeries.coeff (0 : σ →₀ ℕ) (g : MvPowerSeries σ K) = g 0 := rfl

theorem gaussNorm_eq_coeff_zero_of_isEmpty {σ : Type} [IsEmpty σ]
    (w : _root_.Desingularization.LogRegularModels.SeminormPoint k K) (F : MvPowerSeries σ K) :
    Desingularization.SemistableReduction.BallPresentations.gaussNorm w F = w.v (MvPowerSeries.coeff 0 F) := by
  letI : Unique (σ →₀ ℕ) := Finsupp.uniqueOfLeft
  unfold Desingularization.SemistableReduction.BallPresentations.gaussNorm
  rw [ciSup_unique, Subsingleton.elim (default : σ →₀ ℕ) 0]

theorem compExpand_coeff_zero {σ₁ σ₂ : Type} (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K) (f : K) :
    MvPowerSeries.coeff 0 (Desingularization.SemistableReduction.BallPresentations.compExpand τ₁ τ₂ f) =
      MvPowerSeries.coeff 0 (τ₁ (MvPowerSeries.coeff 0 (τ₂ f))) := by
  have h1 : (Finsupp.sumFinsuppEquivProdFinsupp (0 : σ₁ ⊕ σ₂ →₀ ℕ)).1 = 0 := by ext x; simp
  have h2 : (Finsupp.sumFinsuppEquivProdFinsupp (0 : σ₁ ⊕ σ₂ →₀ ℕ)).2 = 0 := by ext x; simp
  show MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp (0 : σ₁ ⊕ σ₂ →₀ ℕ)).1
      (τ₁ (MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp (0 : σ₁ ⊕ σ₂ →₀ ℕ)).2 (τ₂ f))) = _
  rw [h1, h2]

theorem isEmpty_sigma_composeList_trivial :
    IsEmpty (Desingularization.SemistableReduction.BallPresentations.composeList [(_root_.Desingularization.SemistableReduction.SchemeModels.trivialTorusPresentation : Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K)]).σ := by
  show IsEmpty (Fin 0 ⊕ Empty)
  infer_instance

theorem gauss_word_trivialPresentation (w : _root_.Desingularization.LogRegularModels.SeminormPoint k K) (f : K) :
    Desingularization.SemistableReduction.BallPresentations.gaussNorm w ((Desingularization.SemistableReduction.BallPresentations.composeList [(_root_.Desingularization.SemistableReduction.SchemeModels.trivialTorusPresentation : Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K)]).τ f) = w.v f := by
  haveI := isEmpty_sigma_composeList_trivial (k := k) (K := K)
  rw [gaussNorm_eq_coeff_zero_of_isEmpty]
  show w.v (MvPowerSeries.coeff 0 (Desingularization.SemistableReduction.BallPresentations.compExpand
    (⇑(_root_.Desingularization.SemistableReduction.SchemeModels.trivialTorusPresentation : Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K).τ)
    (fun f => MvPowerSeries.C f) f)) = w.v f
  rw [compExpand_coeff_zero, MvPowerSeries.coeff_zero_C, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    Desingularization.SemistableReduction.BallPresentations.LocalPresentation.id0]

end OneCenterCut

theorem ne_top_of_isTransverseCut_self {k K : Type u} [Field k] [Field K] [Algebra k K]
    {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ξ : Subalgebra k K} {c : ℕ}
    (h : IsTransverseCut π ξ ξ c) (hc : 0 < c) : ξ ≠ ⊤ := by
  classical
  rintro rfl
  obtain ⟨C, b, -, -⟩ := h
  have hind : AlgebraicIndependent k C.W := by
    rw [algebraicIndependent_iff]
    intro p hp
    by_contra hne
    exact (C.res.1 p hne).2.1 hp
  have halg : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range C.W)) K := by
    refine ⟨fun f => ?_⟩
    obtain ⟨q, hq0, hq⟩ := C.res.2 f Algebra.mem_top
    have hz : (MvPolynomial.aeval fun o => o.elim f C.W) q = 0 := by
      by_contra hne
      exact hq.2 ⟨hq.1, hne, Algebra.mem_top⟩
    have hnot : ¬ AlgebraicIndependent k (fun o : Option (Fin C.d) => o.elim f C.W) := by
      rw [algebraicIndependent_iff]
      push Not
      exact ⟨q, hz, hq0⟩
    rw [AlgebraicIndependent.option_iff] at hnot
    by_contra hf
    exact hnot ⟨hind, hf⟩
  have hB : IsTranscendenceBasis k C.W :=
    (AlgebraicIndependent.isTranscendenceBasis_iff_isAlgebraic hind).mpr halg
  have hcard := hB.lift_cardinalMk_eq_trdeg
  rw [C.dim] at hcard
  simp only [Cardinal.mk_fin, Cardinal.lift_natCast, Nat.cast_inj] at hcard
  have hcc : c ≤ C.c := by simpa using Fintype.card_le_of_embedding b
  omega

theorem spanIn_subset_of_subset {k K : Type u} [Field k] [Field K] [Algebra k K]
    (R : Subalgebra k K) {S : Set K} (hS : S ⊆ (R : Set K)) :
    _root_.Desingularization.LogRegularModels.spanIn R S ⊆ (R : Set K) := by
  intro x hx
  have hle : Submodule.span R S ≤ (1 : Submodule R K) :=
    Submodule.span_le.mpr (fun s hs => Submodule.mem_one.mpr ⟨⟨s, hS hs⟩, rfl⟩)
  obtain ⟨y, rfl⟩ := Submodule.mem_one.mp (hle hx)
  exact y.2

theorem spanIn_one_eq {k K : Type u} [Field k] [Field K] [Algebra k K] (R : Subalgebra k K) :
    _root_.Desingularization.LogRegularModels.spanIn R {1} = (R : Set K) := by
  refine Set.Subset.antisymm (spanIn_subset_of_subset R (by simp)) ?_
  intro x hx
  have : ((⟨x, hx⟩ : R) • (1 : K)) = x := by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]
  rw [← this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

theorem ideal_subset_of_principalStage {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hP : PrincipalStage X π)
    {R : Subalgebra k K} (hR : R ∈ X) : π R ⊆ (R : Set K) := by
  obtain ⟨⟨s, -, -, hchart, hXs⟩, -⟩ := hP.isNormalVariety
  have hR' := hR
  rw [hXs, Set.mem_iUnion₂] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  have hsub : _root_.Desingularization.LogRegularModels.spec A ⊆ X := by
    rw [hXs]; exact Set.subset_biUnion_of_mem (u := fun A => _root_.Desingularization.LogRegularModels.spec A) hA
  obtain ⟨S, -, hSA, -, hS⟩ := hP.isCoherentIdeal A (hchart A hA) hsub
  rw [hS R hRA]
  apply spanIn_subset_of_subset
  obtain ⟨p, -, rfl⟩ := hRA
  exact hSA.trans (fun x hx => Algebra.subset_adjoin (Or.inl hx))

theorem transverseCutOneCenter_of_inductiveTransversalization (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (n : ℕ) (hE : Desingularization.SemistableReduction.Cubes.LocalRefinementUpToDim k n) (hTF : Desingularization.LogResolution.RegularSystemMonomials.TrivialFrameOfStage k) (hLS : Desingularization.LogResolution.RegularSystemMonomials.InductiveTransversalization k) : Desingularization.LogResolution.RegularSystemMonomials.TransverseCutOneCenter k n := by
  classical
  intro K _ _ X π ξ c htr hP hC hc
  obtain ⟨F, pp, hX, hπ, hdim, hst, hst', hss⟩ := hTF K X π n hP htr
  subst hX hπ
  set A : LocalizedFrame k := ⟨K, 0, F, _root_.Desingularization.SemistableReduction.SchemeModels.trivialChain F, pp⟩ with hA
  have hdimA : A.effectiveDim ≤ n := hdim
  have hsee : A.ExistsIdealSeeingOfSmaller n 0 := by
    intro B hB
    apply hE B
    rcases hB with h | ⟨h, -, -⟩ <;> omega
  haveI := OneCenterCut.isEmpty_sigma_composeList_trivial (k := k) (K := K)
  have hcod : A.CodimLE n := by
    intro w hw
    obtain ⟨hwR, -, R, hRX, hwc⟩ := hw
    have hword : (_root_.Desingularization.SemistableReduction.SchemeModels.trivialChain F).IsPresentationWordAt R
        [_root_.Desingularization.SemistableReduction.SchemeModels.trivialTorusPresentation] :=
      ⟨[], rfl, List.Forall₂.nil⟩
    refine ⟨R, hRX, hwc, _, hword, w, ⟨R, hRX, hwc, hwc.1, hwR, _, hword,
      fun f _ => (OneCenterCut.gauss_word_trivialPresentation w f).symm⟩, R, hRX, hwc,
      0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, by simpa using htr, fun i => i.elim0, ?_⟩
    intro D q _ ⟨α, hα⟩ _
    have h0 : ∀ β : Fin 0 →₀ ℕ, β = 0 := fun β => by ext i; exact i.elim0
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    rw [← map_sum, OneCenterCut.gaussNorm_eq_coeff_zero_of_isEmpty, MvPowerSeries.coeff_zero_C]
    rw [Finset.sum_eq_single (0 : Fin 0 →₀ ℕ)]
    · rw [h0 α] at hα
      exact hα
    · exact fun β _ hβ => absurd (h0 β) hβ
    · exact fun h => MvPolynomial.notMem_support_iff.mp h
  have hσ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal F.X (fun R => (R : Set K)) := by
    intro B _ _
    refine ⟨{1}, Set.finite_singleton 1, by simp, ⟨1, rfl, one_ne_zero⟩, fun R _ => ?_⟩
    exact (spanIn_one_eq R).symm
  have hSH : StratumHypotheses A ξ 0 c Fin.elim0 F.π (fun R => (R : Set K)) :=
    { mem := hC.1
      ne := ne_top_of_isTransverseCut_self (hC.2.2 ξ hC.1 le_rfl hC.2.1) hc
      inv := hss _
      phi := ⟨hst F.π hP.isCoherentIdeal (fun _ _ h => h), hP.isPrincipalAt⟩
      unit := hC.2.1
      sig := ⟨hst _ hσ (fun R _ _ => R.one_mem), fun R _ => ⟨1, (spanIn_one_eq R).symm⟩⟩
      le := fun R hR => ideal_subset_of_principalStage hP hR
      E_st := fun i => i.elim0
      cut := by
        intro R hR hle h1
        obtain ⟨C, b, hS, hcl⟩ := hC.2.2 R hR hle h1
        have hr := OneCenterCut.logCoord_r_eq_zero_of_one_mem C hS h1
        haveI : IsEmpty (Fin C.r) := by rw [hr]; infer_instance
        refine ⟨C, b, hr.symm, hS, ?_, fun i => i.elim0⟩
        rw [hcl, Set.range_eq_empty (fun i : Fin C.r => ((C.e i : Kˣ) : K)), Set.empty_union]
      rc := Or.inr rfl
      snc := fun R _ h => absurd R.one_mem h
      usnc := by
        intro R _ m hm
        simp [A, _root_.Desingularization.SemistableReduction.SchemeModels.trivialChain] at hm }
  obtain ⟨J, hJst, -, -, hcut, hout, -⟩ := hLS A ξ 0 c n 0 Fin.elim0 F.π (fun R => (R : Set K)) hSH (by omega) hcod hsee
  obtain ⟨hcoh, h1⟩ := hst' J hJst
  exact ⟨J, hcoh, h1, hout, fun R' hR' hle => hcut rfl R' hR' hle⟩

end Desingularization.LogResolution.RegularSystemMonomials
