import Desingularization.WeakFactorization.CobordismExistence.TorusStableChainsAndFrames
import Desingularization.SemistableReduction.PositiveCharacteristicResolution.LogBlowupsAndTaylorMaps
import Desingularization.SemistableReduction.PositiveCharacteristicResolution.ResolutionInPositiveCharacteristic
import Desingularization.SemistableReduction.StableCharts.StableChartsInAllAmbients
import Desingularization.LogResolution.RegularSystemMonomials.StageBlowups.StageNormalizedBlowup
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartProperties
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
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
namespace Desingularization.WeakFactorization.CobordismExistence
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses

universe u

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

theorem isOpenIn_self {W : _root_.Desingularization.LogRegularModels.Model k K} (h : _root_.Desingularization.LogRegularModels.IsNormalVariety W) : _root_.Desingularization.LogRegularModels.IsOpenSubspace W W := by
  obtain ⟨⟨s, -, -, hA, hW⟩, -⟩ := h
  refine ⟨subset_rfl, fun R hR => ?_⟩
  have hR' := hR
  rw [hW] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hAs, hRA⟩ := hR'
  refine ⟨A, hA A hAs, hRA, fun x hx => ?_⟩
  rw [hW]
  exact Set.mem_biUnion hAs hx

private theorem spanIn_singleton_one (R : Subalgebra k K) : _root_.Desingularization.LogRegularModels.spanIn R {1} = (R : Set K) := by
  ext x
  simp only [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    simp [Subalgebra.smul_def]
  · intro hx
    exact ⟨⟨x, hx⟩, by simp [Subalgebra.smul_def]⟩

private theorem mem_of_mem_spanIn {R : Subalgebra k K} {S : Set K} (hS : S ⊆ R) {x : K} (hx : x ∈ _root_.Desingularization.LogRegularModels.spanIn R S) : x ∈ R := by
  simp only [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact R.zero_mem
  | add y z _ _ hy hz => exact R.add_mem hy hz
  | smul a y _ hy => simpa [Subalgebra.smul_def] using R.mul_mem a.2 hy

theorem isAdmissibleIdeal_oneIdeal {j : ℕ} (F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k K j) : F.IsAdmissibleIdeal F.X oneIdeal := by
  refine ⟨_root_.Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.isIdeal_oneIdeal F.X, ?_, ?_⟩
  · intro A hA _ _
    refine ⟨{1}, ?_, ?_, fun R _ => (spanIn_singleton_one R).symm⟩
    · intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact A.one_mem
    · intro f hf
      rw [Set.mem_singleton_iff] at hf
      subst hf
      exact ⟨0, F.G.one⟩
  · intro R hR f hf
    have hT : {g | ∃ R₀ ∈ F.X, _root_.Desingularization.LogRegularModels.Dominates R R₀ ∧ g ∈ F.π R₀} ⊆ (R : Set K) := by
      rintro g ⟨R₀, hR₀, hd, hg⟩
      obtain ⟨⟨s, -, -, hA, hX⟩, -⟩ := F.var
      have hR₀' := hR₀
      rw [hX] at hR₀'
      simp only [Set.mem_iUnion] at hR₀'
      obtain ⟨A, hAs, hRA⟩ := hR₀'
      have hsub : _root_.Desingularization.LogRegularModels.spec A ⊆ F.X := by
        intro x hx
        rw [hX]
        exact Set.mem_biUnion hAs hx
      obtain ⟨S, -, hSA, -, hS⟩ := F.idl A (hA A hAs) hsub
      rw [hS R₀ hRA] at hg
      obtain ⟨p, -, hp⟩ := hRA
      have hAR : A ≤ R₀ := by
        intro x hx
        rw [hp]
        exact Algebra.subset_adjoin (Or.inl hx)
      exact hd.1 (mem_of_mem_spanIn (hSA.trans hAR) hg)
    have hfR : f ∈ R := mem_of_mem_spanIn hT hf
    exact ⟨hfR, 1, by rw [pow_one]; exact Submodule.subset_span hfR⟩

theorem dominates_trans {a b c : Subalgebra k K} (h1 : _root_.Desingularization.LogRegularModels.Dominates a b) (h2 : _root_.Desingularization.LogRegularModels.Dominates b c) : _root_.Desingularization.LogRegularModels.Dominates a c := by
  exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem exists_dominates_of_mem_normalizedBlowup {W : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R' : Subalgebra k K} (h : R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W J) :
    ∃ R ∈ W, _root_.Desingularization.LogRegularModels.Dominates R' R := by
  obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := h
  exact ⟨R, hR, hd⟩

theorem subset_radical_trans {R : Subalgebra k K} {A B C : Set K} (hB : B ⊆ R) (hAB : A ⊆ _root_.Desingularization.LogRegularModels.radical R B)
    (hBC : B ⊆ _root_.Desingularization.LogRegularModels.radical R C) : A ⊆ _root_.Desingularization.LogRegularModels.radical R C := by
  exact hAB.trans (_root_.Desingularization.SemistableReduction.BallFamilies.ChainLiftsToEquivariant.radical_subset_of_subset hBC)

theorem isLocalSubalgebra_of_mem_normalizedBlowup {W : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R' : Subalgebra k K} (h : R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W J) : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R' := by
  obtain ⟨R, hR, j, hj, hj0, A, hA, hRA, hd⟩ := h
  exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.isLocalSubalgebra_of_mem_spec (_root_.Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k) hRA

end

private theorem mem_mulIdeal_of_mem_of_mem_spanIn {k K : Type u} [Field k] [Field K] [Algebra k K]
    {I J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {x y : K} (hx : x ∈ I R) (hy : y ∈ _root_.Desingularization.LogRegularModels.spanIn R (J R)) :
    x * y ∈ _root_.Desingularization.SemistableReduction.BallPresentations.mulIdeal I J R := by
  simp only [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at hy
  show x * y ∈ (Submodule.span R {f | ∃ a ∈ I R, ∃ b ∈ J R, f = a * b} : Set K)
  rw [SetLike.mem_coe]
  induction hy using Submodule.span_induction with
  | mem b hb => exact Submodule.subset_span ⟨x, hx, b, hb, rfl⟩
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add b c _ _ hb hc => rw [mul_add]; exact Submodule.add_mem _ hb hc
  | smul c b _ hb =>
    have e : x * (c • b) = c • (x * b) := by
      simp only [Subalgebra.smul_def, smul_eq_mul]; ring
    rw [e]; exact Submodule.smul_mem _ c hb

private theorem subset_radical_mulIdeal_powIdeal {k K : Type u} [Field k] [Field K] [Algebra k K]
    {I J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {S : Set K} (e : ℕ)
    (h1 : S ⊆ _root_.Desingularization.LogRegularModels.radical R (I R)) (h2 : S ⊆ _root_.Desingularization.LogRegularModels.radical R (J R)) :
    S ⊆ _root_.Desingularization.LogRegularModels.radical R (_root_.Desingularization.SemistableReduction.BallPresentations.mulIdeal (_root_.Desingularization.SemistableReduction.BallPresentations.powIdeal I e) J R) := by
  intro f hf
  obtain ⟨hfR, n, hn⟩ := h1 hf
  obtain ⟨-, m, hm⟩ := h2 hf
  refine ⟨hfR, n * e + m, ?_⟩
  rw [pow_add, pow_mul]
  apply Submodule.subset_span
  apply mem_mulIdeal_of_mem_of_mem_spanIn _ hm
  show (f ^ n) ^ e ∈ ((Submodule.span R (I R) ^ e : Submodule R K) : Set K)
  rw [SetLike.mem_coe]
  exact Submodule.pow_mem_pow _ hn e

private theorem memLocalRings_of_dominates {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
    {i : K →ₐ[k] L} {z : L} {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R R' : Subalgebra k L}
    (h : _root_.Desingularization.WeakFactorization.BirationalCobordism.MemLocalRings i z Y I R) (hd : _root_.Desingularization.LogRegularModels.Dominates R' R) : _root_.Desingularization.WeakFactorization.BirationalCobordism.MemLocalRings i z Y I R' := by
  rcases h with h | ⟨R₀, hR₀, hlo, g, hg, hg0, hz, hf⟩
  · exact Or.inl (hd.1 h)
  · exact Or.inr ⟨R₀, hR₀, ⟨hlo.1.trans hd.1, hlo.2.trans hd.2⟩, g, hg, hg0, hd.1 hz, fun f hf' => hd.1 (hf f hf')⟩

private theorem eq_of_mem_normalizedBlowup_of_one_mem {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ}
    (hSS : _root_.Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hNV : _root_.Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k)
    (hND : _root_.Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription k)
    {F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k K j} {W : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (hcov : F.G.IsCoveredByInvariantCharts W) (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal W J)
    {R R' : Subalgebra k K} (hR : R ∈ W) (h1 : (1 : K) ∈ J R) (hR' : R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W J)
    (hd : _root_.Desingularization.LogRegularModels.Dominates R' R) : R' = R := by
  have hsub : J R ⊆ R := _root_.Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.subset_of_isCoherentIdeal (F := F) hcov hJ hR
  have hspan : _root_.Desingularization.LogRegularModels.spanIn R (J R) = J R :=
    _root_.Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.spanIn_eq_self_of_isCoherentIdeal (F := F) hcov hJ hR
  have hJ1 : J R = _root_.Desingularization.LogRegularModels.spanIn R {1} :=
    _root_.Desingularization.LogResolution.RegularSystemMonomials.StageBlowups.eq_spanIn_one_of_one_mem hsub hspan h1
  obtain ⟨s, hs, -, hR's⟩ := (hND.at_pt hW hJ hR hJ1).1 ⟨hR', hd.1⟩
  rw [Set.mem_singleton_iff] at hs
  subst hs
  obtain ⟨hloc, hnorm⟩ :=
    _root_.Desingularization.SemistableReduction.BallFamilies.CubeBlowupLiesOverBlowup.isLocalSubalgebra_and_isNormal_of_mem_variety hSS hNV hW hR
  refine _root_.Desingularization.SemistableReduction.SingularLocusIdeals.ExistsChartBlowupSnc.eq_of_dominates_of_isNormal hSS hloc hd hR's hnorm le_rfl ?_
  intro h hh
  rw [Set.mem_singleton_iff] at hh
  subst hh
  rw [div_one]
  exact R.one_mem

theorem equivariantResolution_of_torusChain_and_frames (k : Type u) [Field k] : EquivariantResolutionOfFrames k := by
  intro hC hY hB _ p _ _ K L _ _ _ _ F Y I hYn hYr hI hBl F0 hX0 hG0 hπ0
  have hPB : Desingularization.PerfectBaseField k := ⟨inferInstance⟩
  have hMn := Desingularization.SemistableReduction.strong_embedded_local_uniformization k p 0
  have hSS : _root_.Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k := _root_.Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have hGP : _root_.Desingularization.SemistableReduction.BirationalAlgebra.GradingProperties k := _root_.Desingularization.SemistableReduction.BirationalAlgebra.gradingProperties_of_subalgebraSpectrumProperties k hSS
  have hNV : _root_.Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k := _root_.Desingularization.SemistableReduction.BirationalAlgebra.normalVarietyProperties_of_gradingProperties k hSS hGP
  have hCI : _root_.Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties k := _root_.Desingularization.SemistableReduction.BirationalAlgebra.coherentIdealProperties_of_normalVarietyProperties hSS hGP hNV
  have hCE : _root_.Desingularization.SemistableReduction.BirationalAlgebra.ClosureExtensionProperties k := _root_.Desingularization.SemistableReduction.BirationalAlgebra.closureExtensionProperties_of_gradingProperties k hSS hGP hNV
  have hIC : _root_.Desingularization.SemistableReduction.BirationalAlgebra.IntegralClosureProperties k := _root_.Desingularization.SemistableReduction.BirationalAlgebra.integralClosureProperties_of_subalgebraSpectrumProperties k hSS
  have hND : _root_.Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription k := _root_.Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedBlowup_basic_properties k p 0 hMn
  have hNP : _root_.Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupProperties k := _root_.Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedBlowupProperties k p 0 hMn
  obtain ⟨hadmT, hMemT, hMemUp, hRegT, F1, pp1, hX1, hG1, hπ1, hrad1⟩ :=
    hB K L F Y I hYn hYr hI hBl F0 hX0 hG0 hπ0
  obtain ⟨c1, -, hcS⟩ := hC F1 F1.X
  obtain ⟨F0', hX', hG', hπ', hadmG', -⟩ := hY K L F Y I hYn hYr hI
  set G0 := _root_.Desingularization.WeakFactorization.BirationalCobordism.gradedIdeal F.embedding F.gradingElement Y (_root_.Desingularization.WeakFactorization.BirationalCobordism.cobordismIdeals I) (fun _ => oneIdeal) with hG0def
  set T := twistedIdeal F.embedding F.gradingElement Y I with hTdef
  have hBdef : _root_.Desingularization.WeakFactorization.BirationalCobordism.blowupOfProduct F.embedding F.gradingElement Y I = _root_.Desingularization.LogRegularModels.normalizedBlowup F0.X G0 := by
    rw [hX0]; rfl
  rw [hBdef] at hadmT hMemT hMemUp hRegT hX1 hπ1
  set B := _root_.Desingularization.LogRegularModels.normalizedBlowup F0.X G0 with hBdef'
  have hadmG0 : F0.IsAdmissibleIdeal F0.X G0 := by
    have e1 : F0.X = F0'.X := hX0.trans hX'.symm
    have e2 : F0.G = F0'.G := hG0.trans hG'.symm
    have e3 : F0.π = F0'.π := hπ0.trans hπ'.symm
    unfold _root_.Desingularization.LogRegularModels.TorusInvariantPair.IsAdmissibleIdeal
    rw [e1, e2, e3]
    exact hadmG'
  have hX0n : _root_.Desingularization.LogRegularModels.IsNormalVariety F0.X := F0.var
  have hBv := _root_.Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.var hND hX0n hadmG0.1
  have hBn : _root_.Desingularization.LogRegularModels.IsNormalVariety B := hBv.1
  have hBcov : F0.G.IsCoveredByInvariantCharts B := hBv.2.2.2 F0.G F0.inv hadmG0.2.1
  have hX1n : _root_.Desingularization.LogRegularModels.IsNormalVariety F1.X := F1.var
  have hGG : F1.G = F0.G := hG1.trans hG0.symm
  have hX1cov : F0.G.IsCoveredByInvariantCharts F1.X := hGG ▸ F1.inv
  let A : _root_.Desingularization.SemistableReduction.Cubes.LocalizedFrame k := _root_.Desingularization.SemistableReduction.Cubes.LocalizedFrame.mk L 1 F1 c1 pp1
  have hstab : ∀ J, A.IsStable J ↔ F1.IsAdmissibleIdeal F1.X J := fun J => hcS F1.X J
  have hSee : A.ExistsIdealSeeingOnRegion :=
    _root_.Desingularization.SemistableReduction.LocalRefinement.ResolutionTheorems.localRefinementUpToDim
      _root_.Desingularization.SemistableReduction.FormalFlows.existsStableChartAdaptedToAxesInAllAmbients k p A.effectiveDim A le_rfl
  have hone : A.IsStable oneIdeal := (hstab _).2 (isAdmissibleIdeal_oneIdeal F1)
  have hσ : _root_.Desingularization.SemistableReduction.SingularLocusIdeals.IsStablePrincipal A oneIdeal := by
    refine ⟨hone, fun R _ => ⟨1, ?_⟩⟩
    exact (spanIn_singleton_one R).symm
  obtain ⟨a, ha_st, ha_snc, -⟩ := _root_.Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.existsStableSncModel k p 0 hMn A oneIdeal oneIdeal hSee hone hσ
    (fun R _ h => (h R.one_mem).elim)
  have hadm_a : F1.IsAdmissibleIdeal F1.X a := (hstab a).1 ha_st
  have hLO1 : _root_.Desingularization.SemistableReduction.BirationalAlgebra.LiesOver F1.X B := by
    intro R' hR'
    rw [hX1] at hR'
    exact exists_dominates_of_mem_normalizedBlowup hR'
  have hLO0 : _root_.Desingularization.SemistableReduction.BirationalAlgebra.LiesOver B F0.X := fun R' hR' => exists_dominates_of_mem_normalizedBlowup hR'
  obtain ⟨hTpc, hTpcos, hTpinv⟩ := _root_.Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties.pull_idl hCI hBn (isOpenIn_self hX1n) hLO1 hadmT.1
  obtain ⟨hGpc, hGpcos, hGpinv⟩ := _root_.Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties.pull_idl hCI hX0n (isOpenIn_self hBn) hLO0 hadmG0.1
  have ha_coh : _root_.Desingularization.LogRegularModels.IsCoherentIdeal (_root_.Desingularization.LogRegularModels.normalizedBlowup B T) a := by
    rw [← hX1]; exact hadm_a.1
  have hX1n' : _root_.Desingularization.LogRegularModels.IsNormalVariety (_root_.Desingularization.LogRegularModels.normalizedBlowup B T) := by
    rw [← hX1]; exact hX1n
  obtain ⟨d₀, hd₀⟩ := _root_.Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupComp.eventually_pull_closeUp_mulIdeal_powIdeal_eq hSS hND hCI hBn hadmT.1 ha_coh
  have hcomp1 := _root_.Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupComp.normalizedBlowup_closeUp_mulIdeal_eq_iterated hSS hNV hCI hIC hND hNP hCE
    hBn hadmT.1 ha_coh hd₀ (d := d₀ + 1) le_rfl
  set M1 := _root_.Desingularization.SemistableReduction.BallPresentations.mulIdeal (_root_.Desingularization.SemistableReduction.BallPresentations.powIdeal (_root_.Desingularization.LogRegularModels.pullback B T) (d₀ + 1)) a with hM1
  set J1 := _root_.Desingularization.LogRegularModels.extendByClosure (_root_.Desingularization.LogRegularModels.normalizedBlowup B T) M1 with hJ1
  have hM1c : _root_.Desingularization.LogRegularModels.IsCoherentIdeal F1.X M1 :=
    (_root_.Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties.ops hCI ((_root_.Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties.ops hCI hTpc hTpc).2.2.1 (d₀ + 1)) hadm_a.1).1
  have hM1c' : _root_.Desingularization.LogRegularModels.IsCoherentIdeal (_root_.Desingularization.LogRegularModels.normalizedBlowup B T) M1 := by
    rw [← hX1]; exact hM1c
  have hJ1c : _root_.Desingularization.LogRegularModels.IsCoherentIdeal B J1 := _root_.Desingularization.SemistableReduction.BirationalAlgebra.ClosureExtensionProperties.isIdealSheaf_closure hSS hNV hX1n' hM1c' B
  obtain ⟨e₀, he₀⟩ := _root_.Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupComp.eventually_pull_closeUp_mulIdeal_powIdeal_eq hSS hND hCI hX0n hadmG0.1 hJ1c
  have hcomp2 := _root_.Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupComp.normalizedBlowup_closeUp_mulIdeal_eq_iterated hSS hNV hCI hIC hND hNP hCE
    hX0n hadmG0.1 hJ1c he₀ (d := e₀ + 1) le_rfl
  set M2 := _root_.Desingularization.SemistableReduction.BallPresentations.mulIdeal (_root_.Desingularization.SemistableReduction.BallPresentations.powIdeal (_root_.Desingularization.LogRegularModels.pullback F0.X G0) (e₀ + 1)) J1 with hM2
  set J2 := _root_.Desingularization.LogRegularModels.extendByClosure B M2 with hJ2
  have hN : _root_.Desingularization.LogRegularModels.normalizedBlowup F0.X J2 = _root_.Desingularization.LogRegularModels.normalizedBlowup F1.X a := by
    rw [hcomp2, hcomp1, hX1]
  have hNv := _root_.Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.var hND hX1n hadm_a.1
  have hNn : _root_.Desingularization.LogRegularModels.IsNormalVariety (_root_.Desingularization.LogRegularModels.normalizedBlowup F1.X a) := hNv.1
  have hLON : _root_.Desingularization.SemistableReduction.BirationalAlgebra.LiesOver (_root_.Desingularization.LogRegularModels.normalizedBlowup F1.X a) F1.X :=
    fun R' hR' => exists_dominates_of_mem_normalizedBlowup hR'
  have hNcov : F1.G.IsCoveredByInvariantCharts (_root_.Desingularization.LogRegularModels.normalizedBlowup F1.X a) := hNv.2.2.2 F1.G F1.inv hadm_a.2.1
  have hOneMem : _root_.Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem F1.X F1.π a := by
    intro R hR h1
    have hp : (1 : L) ∈ _root_.Desingularization.LogRegularModels.pullback F1.X F1.π R := Submodule.subset_span ⟨R, hR, ⟨le_rfl, subset_rfl⟩, h1⟩
    obtain ⟨-, n, hn⟩ := hadm_a.2.2 R hR hp
    rw [one_pow, _root_.Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.spanIn_eq_self_of_isCoherentIdeal
      (F := F1) F1.inv hadm_a.1 hR] at hn
    exact hn
  obtain ⟨-, -, -, hSt4, -⟩ := _root_.Desingularization.LogResolution.RegularSystemMonomials.stageNormalizedBlowup k L F1.X F1.π a
    hX1n F1.idl F1.reg hadm_a.1 hOneMem
  have hTsub : ∀ R ∈ B, T R ⊆ R := fun R hR =>
    _root_.Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.subset_of_isCoherentIdeal (F := F0) hBcov hadmT.1 hR
  have hTspan : ∀ R ∈ B, _root_.Desingularization.LogRegularModels.spanIn R (T R) = T R := fun R hR =>
    _root_.Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.spanIn_eq_self_of_isCoherentIdeal (F := F0) hBcov hadmT.1 hR
  have hT1 : ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup F1.X a, R' ∈ F1.X → (1 : L) ∈ F1.π R' →
      ∃ R₂ ∈ B, _root_.Desingularization.LogRegularModels.Dominates R' R₂ ∧ (1 : L) ∈ T R₂ := by
    intro R' hR' hR'X1 h1π
    obtain ⟨R₂, hR₂, hd₂⟩ := hLO1 R' hR'X1
    have hloc' := isLocalSubalgebra_of_mem_normalizedBlowup hR'
    rw [hπ1, _root_.Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties.pull_at hCI hBn hR₂ hloc' hd₂] at h1π
    exact ⟨R₂, hR₂, hd₂,
      _root_.Desingularization.LogResolution.RegularSystemMonomials.StageBlowups.one_mem_of_one_mem_spanIn_of_dominates
        hSS hloc' hd₂ (hTsub R₂ hR₂) (hTspan R₂ hR₂) h1π⟩
  have hmemD : ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup F1.X a, (1 : L) ∈ _root_.Desingularization.LogRegularModels.pullback F1.X F1.π R' ↔
      _root_.Desingularization.WeakFactorization.BirationalCobordism.MemLocalRings F.embedding F.gradingElement Y I R' := by
    intro R' hR'
    constructor
    · intro h1
      obtain ⟨hR'X1, h1π⟩ := hSt4 R' hR' h1
      obtain ⟨R₂, hR₂, hd₂, h1T⟩ := hT1 R' hR' hR'X1 h1π
      exact memLocalRings_of_dominates ((hMemT R₂ hR₂).1 h1T) hd₂
    · intro hm
      have hloc' := isLocalSubalgebra_of_mem_normalizedBlowup hR'
      obtain ⟨R₁, hR₁, hd₁⟩ := hLON R' hR'
      obtain ⟨R₂, hR₂, hd₂⟩ := hLO1 R₁ hR₁
      have hm₂ := hMemUp R₂ hR₂ R' hloc' (dominates_trans hd₁ hd₂) hm
      have h1T := (hMemT R₂ hR₂).2 hm₂
      have h1π : (1 : L) ∈ F1.π R₁ := by
        rw [hπ1]; exact Submodule.subset_span ⟨R₂, hR₂, hd₂, h1T⟩
      exact Submodule.subset_span ⟨R₁, hR₁, hd₁, h1π⟩
  have hM2c : _root_.Desingularization.LogRegularModels.IsCoherentIdeal B M2 :=
    (_root_.Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties.ops hCI ((_root_.Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties.ops hCI hGpc hGpc).2.2.1 (e₀ + 1)) hJ1c).1
  have hJ2c : _root_.Desingularization.LogRegularModels.IsCoherentIdeal F0.X J2 := _root_.Desingularization.SemistableReduction.BirationalAlgebra.ClosureExtensionProperties.isIdealSheaf_closure hSS hNV hBn hM2c F0.X
  have hGpinv' : F0.G.IsInvariantIdeal B (_root_.Desingularization.LogRegularModels.pullback F0.X G0) := hGpinv F0.G F0.inv hBcov hadmG0.2.1
  have hTpinv' : F0.G.IsInvariantIdeal F1.X (_root_.Desingularization.LogRegularModels.pullback B T) := hTpinv F0.G hBcov hX1cov hadmT.2.1
  have ha_inv : F0.G.IsInvariantIdeal F1.X a := hGG ▸ hadm_a.2.1
  have hM1inv : F0.G.IsInvariantIdeal F1.X M1 :=
    (_root_.Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties.ops_inv hCI ((_root_.Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties.ops hCI hTpc hTpc).2.2.1 (d₀ + 1))
      ((_root_.Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties.ops_inv hCI hTpc hTpinv' hTpinv').2.2.1 (d₀ + 1)) ha_inv).1
  have hJ1inv : F0.G.IsInvariantIdeal B J1 :=
    _root_.Desingularization.SemistableReduction.BirationalAlgebra.ClosureExtensionProperties.isInvariantIdeal_extendByClosure hSS hGP hNV hX1n' hM1c' B
      (by rw [← hX1]; exact hX1cov) (by rw [← hX1]; exact hM1inv)
  have hM2inv : F0.G.IsInvariantIdeal B M2 :=
    (_root_.Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties.ops_inv hCI ((_root_.Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties.ops hCI hGpc hGpc).2.2.1 (e₀ + 1))
      ((_root_.Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties.ops_inv hCI hGpc hGpinv' hGpinv').2.2.1 (e₀ + 1)) hJ1inv).1
  have hJ2inv : F0.G.IsInvariantIdeal F0.X J2 :=
    _root_.Desingularization.SemistableReduction.BirationalAlgebra.ClosureExtensionProperties.isInvariantIdeal_extendByClosure hSS hGP hNV hBn hM2c F0.X hBcov hM2inv
  have hLO00 : _root_.Desingularization.SemistableReduction.BirationalAlgebra.LiesOver F0.X F0.X := fun R hR => ⟨R, hR, ⟨le_rfl, subset_rfl⟩⟩
  have hπ0c : _root_.Desingularization.LogRegularModels.IsCoherentIdeal F0.X (_root_.Desingularization.LogRegularModels.pullback F0.X F0.π) :=
    (_root_.Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties.pull_idl hCI hX0n (isOpenIn_self hX0n) hLO00 F0.idl).1
  have hπ0cB : _root_.Desingularization.LogRegularModels.IsCoherentIdeal B (_root_.Desingularization.LogRegularModels.pullback F0.X F0.π) :=
    (_root_.Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties.pull_idl hCI hX0n (isOpenIn_self hBn) hLO0 F0.idl).1
  have hcosM1 : _root_.Desingularization.LogRegularModels.IsCosupportedIn (_root_.Desingularization.LogRegularModels.normalizedBlowup B T) M1 (_root_.Desingularization.LogRegularModels.pullback B (_root_.Desingularization.LogRegularModels.pullback F0.X F0.π)) := by
    intro R hR
    have hR1 : R ∈ F1.X := by rw [hX1]; exact hR
    have hloc := isLocalSubalgebra_of_mem_normalizedBlowup hR
    have hpp : _root_.Desingularization.LogRegularModels.pullback B (_root_.Desingularization.LogRegularModels.pullback F0.X F0.π) R = _root_.Desingularization.LogRegularModels.pullback F0.X F0.π R :=
      _root_.Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties.pull_pull hCI hX0n hBn hLO0 hloc (hLO1 R hR1)
    rw [hpp]
    apply subset_radical_mulIdeal_powIdeal
    · have := hTpcos _ hadmT.2.2 R hR1
      rwa [hpp] at this
    · refine subset_radical_trans ?_ (hrad1 R hR1) ?_
      · exact _root_.Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.subset_of_isCoherentIdeal (F := F1) F1.inv F1.idl hR1
      · intro f hf
        exact hadm_a.2.2 R hR1 (Submodule.subset_span ⟨R, hR1, ⟨le_rfl, subset_rfl⟩, hf⟩)
  have hJ1cos : _root_.Desingularization.LogRegularModels.IsCosupportedIn B J1 (_root_.Desingularization.LogRegularModels.pullback F0.X F0.π) :=
    _root_.Desingularization.SemistableReduction.BirationalAlgebra.ClosureExtensionProperties.isCosupportedIn_extendByClosure hSS hNV hX1n' hM1c' hBn hπ0cB hcosM1
  have hcosM2 : _root_.Desingularization.LogRegularModels.IsCosupportedIn B M2 (_root_.Desingularization.LogRegularModels.pullback F0.X (_root_.Desingularization.LogRegularModels.pullback F0.X F0.π)) := by
    intro R hR
    have hloc := isLocalSubalgebra_of_mem_normalizedBlowup hR
    have hpp : _root_.Desingularization.LogRegularModels.pullback F0.X (_root_.Desingularization.LogRegularModels.pullback F0.X F0.π) R = _root_.Desingularization.LogRegularModels.pullback F0.X F0.π R :=
      _root_.Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties.pull_pull hCI hX0n hX0n hLO00 hloc (hLO0 R hR)
    rw [hpp]
    apply subset_radical_mulIdeal_powIdeal
    · have := hGpcos _ hadmG0.2.2 R hR
      rwa [hpp] at this
    · exact hJ1cos R hR
  have hJ2cos : _root_.Desingularization.LogRegularModels.IsCosupportedIn F0.X J2 (_root_.Desingularization.LogRegularModels.pullback F0.X F0.π) :=
    _root_.Desingularization.SemistableReduction.BirationalAlgebra.ClosureExtensionProperties.isCosupportedIn_extendByClosure hSS hNV hBn hM2c hX0n hπ0c hcosM2
  have hDF := _root_.Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.dimensionFormulaAtPoint k p 0 hMn
  have hDpull := _root_.Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties.pull_idl hCI hX1n (isOpenIn_self hNn) hLON F1.idl
  rw [hBdef]
  refine ⟨J2, _root_.Desingularization.LogRegularModels.pullback F1.X F1.π, ⟨hJ2c, hJ2inv, hJ2cos⟩, ?_⟩
  rw [hN]
  refine ⟨hNn, hG1 ▸ hNcov, ?_, hDpull.1, hG1 ▸ hDpull.2.2 F1.G F1.inv hNcov F1.πinv, fun R hR => (ha_snc R hR).1, hmemD, ?_, ?_, ?_⟩
  · intro R hR
    have hloc := isLocalSubalgebra_of_mem_normalizedBlowup hR
    have : IsLocalRing R := hSS.loc_iff.1 hloc
    obtain ⟨A', hA', hRA', -⟩ := hNV.pt hNn hR
    exact (_root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity.isRegularLocalRing_and_exists_params_of_snc hSS hDF _ R ⟨A', hA', hRA'⟩ (ha_snc R hR).1).1
  · intro R' hR' hm
    have h1T := (hMemT R' hR').2 hm
    have hX1mem : R' ∈ F1.X := by
      rw [hX1]; exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.mem_normalizedBlowup_of_one_mem hND hBn hadmT.1 hR' h1T
    have h1π : (1 : L) ∈ F1.π R' := by
      rw [hπ1]; exact Submodule.subset_span ⟨R', hR', ⟨le_rfl, subset_rfl⟩, h1T⟩
    exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.mem_normalizedBlowup_of_one_mem hND hX1n hadm_a.1 hX1mem (hOneMem R' hX1mem h1π)
  · intro R' hR' hm
    obtain ⟨hR'X1, h1π⟩ := hSt4 R' hR' ((hmemD R' hR').2 hm)
    obtain ⟨R₂, hR₂, hd₂, h1T⟩ := hT1 R' hR' hR'X1 h1π
    have hR'B : R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup B T := by rw [← hX1]; exact hR'X1
    rw [eq_of_mem_normalizedBlowup_of_one_mem hSS hNV hND (F := F0) hBcov hBn hadmT.1 hR₂ h1T hR'B hd₂]
    exact hR₂
  · intro R' hR'
    obtain ⟨R₁, hR₁, hd₁⟩ := hLON R' hR'
    obtain ⟨R₂, hR₂, hd₂⟩ := hLO1 R₁ hR₁
    exact ⟨R₂, hR₂, dominates_trans hd₁ hd₂⟩

end Desingularization.WeakFactorization.CobordismExistence
