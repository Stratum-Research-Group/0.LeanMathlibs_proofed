import Desingularization.LogResolution.RegularSystemMonomials.Transversalization
import Desingularization.SemistableReduction.SncBlowups.ChartBlowupSnc
import Desingularization.Statements
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.RegularSystemMonomials
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals Submodule Desingularization.SemistableReduction.SingularLocusIdeals.ExistsChartBlowupSnc
universe u

private theorem transverseCut_of_conormalGen {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hNF : Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite k) (hI : Desingularization.SemistableReduction.BirationalAlgebra.IntegralClosureProperties k)
    (hLG : Desingularization.SemistableReduction.SingularLocusIdeals.ChartBlowupGeneratesClosureIdeal k) (hSL : Desingularization.LogResolution.RegularSystemMonomials.LogCoordinatesLiftFromResidue k) (hNP : Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedBlowupChartEqAdjoinPow k) (hBI : Desingularization.SemistableReduction.SingularLocusIdeals.BlowupIdentification k) (hDG : Desingularization.SemistableReduction.SingularLocusIdeals.ConormalGenOfDeltaPrincipal k)
    (hSF : Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties k) (hCB : Desingularization.SemistableReduction.SingularLocusIdeals.ConsequencesOfCut k)
    {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
    (O ξ : Subalgebra k K) (ρ : ↥ξ →ₐ[k] K') (c : ℕ) (x : Fin 0 → K) (φ : ↥ξ) (p : K) (S : Set K')
    (hO : LogRegularModels.IsAffineChart O) (hξ : ξ ∈ LogRegularModels.spec O) (hρ : IsResidueMap ξ ρ)
    (hφO : (φ : K) ∈ O) (hφ : LogRegularModels.IsUnitIn ξ φ) (hpO : p ∈ O) (hpφ : p ∈ LogRegularModels.radical O {(φ : K)})
    (hcut : ∀ R ∈ LogRegularModels.spec O, R ≤ ξ → LogRegularModels.IsUnitIn R φ →
      CutWithBoundaryIdeals (fun _ => {p}) ξ R (fun i R => LogRegularModels.spanIn R {x i}) c)
    (hSf : S.Finite) (hSN : S ⊆ ↑(LogRegularModels.normalization (residueImage ρ O)))
    (hφS : ρ φ ∈ LogRegularModels.radical (LogRegularModels.normalization (residueImage ρ O)) S)
    (hsnc : ∀ a ∈ S, a ≠ 0 → ∀ T ∈ LogRegularModels.spec (normalizedBlowupChart (LogRegularModels.normalization (residueImage ρ O)) S a),
      LogRegularModels.IsRegularWithNormalCrossings (fun _ => {ρ φ}) T)
    (y0 : Fin c → K) (hy0 : IsMinimalGeneratingSystem ξ y0)
    (hconf : ∀ a ∈ S, a ≠ 0 → ∀ T ∈ LogRegularModels.spec (normalizedBlowupChart (LogRegularModels.normalization (residueImage ρ O)) S a),
      ∃ g, g ≠ 0 ∧ LogRegularModels.spanIn T (mulInvIdeal (LogRegularModels.normalization (residueImage ρ O)) (conormalMinors ρ y0 (closureIdeal ξ O))) = LogRegularModels.spanIn T {g}) :
    ∃ s₀ d₀, ∀ s ≥ s₀, ∀ d ≥ d₀, ∃ e₀, ∀ e ≥ e₀, ∀ (g : K), g ≠ 0 → ∀ (R' : Subalgebra k K),
      g ∈ weightedBlowupIdeal (fun _ => chartPreimageIdeal O ρ φ S s d) (fun _ => Set.range x) (closureIdeal ξ) e (2 * e) O →
      R' ∈ LogRegularModels.spec (normalizedBlowupChart O (weightedBlowupIdeal (fun _ => chartPreimageIdeal O ρ φ S s d) (fun _ => Set.range x) (closureIdeal ξ) e (2 * e) O) g) →
      R' ≤ ξ → IsTransverseCut (fun _ => {p}) ξ R' c := by
  classical
  have hOξ : O ≤ ξ := le_of_mem_spec hξ
  have hξl : IsLocalSubalgebra ξ := (hB.spec_iff.mp hξ).1
  have hφ0 : (φ : K) ≠ 0 := hφ.2.1
  have hxO : ∀ i : Fin 0, x i ∈ O := fun i => i.elim0
  have hcd := fun R (hR : R ∈ LogRegularModels.spec O) (hRξ : R ≤ ξ) (hRφ : LogRegularModels.IsUnitIn R φ) =>
    isNormal_residueImage_and_trdeg_eq_of_cutWithBoundaryIdeals hB hCB hSF hO hR hRξ hξ hρ (hcut R hR hRξ hRφ)
  have htr := (hcd ξ hξ le_rfl hφ).2.2.2.1
  obtain ⟨t0, ht0⟩ := exists_pow_mul_mem_residueImage_of_mem_normalization hB hNF hO hξ hρ φ hφO hφ
    (fun R hR hRξ hRφ => (hcd R hR hRξ hRφ).1)
  have hNc := (hNF (residueImage_fg ρ hOξ hO.1) (spansFractionField_residueImage hB hξ hρ)).1
  obtain ⟨d1, hd1⟩ := hNP (LogRegularModels.normalization (residueImage ρ O)) S hNc hSf hSN
  obtain ⟨t1, ht1⟩ := exists_pow_mul_mem_nonUnitSpan_sq_sup_span hB hO hξ hφO hφ0 x hxO
    (fun R hR hRξ hRφ => (hcd R hR hRξ hRφ).2.1)
  obtain ⟨t2, ht2⟩ := exists_pow_mem_spanIn_of_prod_mem_radical hB hO hξ hφO hφ0 x hxO
    (fun R hR hRξ hRφ => (hcd R hR hRξ hRφ).2.2.1)
  refine ⟨t0 + 1, max d1 1, fun s hs d hd => ?_⟩
  obtain ⟨hJO, hJ0, hJc, hJ2, ⟨n0, hn0⟩, hJ5⟩ :=
    chartPreimageIdeal_subset_and_mem_integralClosureIdeal hI hρ hOξ hφO hφ hNc.2.2 hSN hφS ht0 hs
  have hJφI : span (↥O) (chartPreimageIdeal O ρ φ S s d) ≤ (↥O ∙ (φ : K)) ⊔ nonUnitSpan O ξ := by
    refine span_le.mpr fun f hf => ?_
    obtain ⟨u, huO, hu⟩ := hJ2 f hf
    have h1 : (φ : K) * u ∈ (↥O ∙ (φ : K)) :=
      Submodule.mem_span_singleton.mpr ⟨⟨u, huO⟩, by rw [Subalgebra.smul_def]; exact mul_comm _ _⟩
    have h2 : f - (φ : K) * u ∈ nonUnitSpan O ξ :=
      (mem_nonUnitSpan hξl hOξ).mpr ⟨O.sub_mem (hJO hf) (O.mul_mem hφO huO), hu⟩
    have : f = (φ : K) * u + (f - (φ : K) * u) := by ring
    rw [this]
    exact Submodule.add_mem_sup h1 h2
  have hI1 : nonUnitSpan O ξ ≤ 1 := fun f hf => mem_one_of_mem ((mem_nonUnitSpan hξl hOξ).mp hf).1
  obtain ⟨eL, hL⟩ := hLG O ξ (nonUnitSpan O ξ) (span (↥O) (chartPreimageIdeal O ρ φ S s d))
    (interSubmodule hOξ (nonUnitSpan O ξ) (maximalIdealSqSupSpan ξ x)) 0 c t1 x
    (hB.chart hO).1 hξl hOξ (fun f => mem_nonUnitSpan hξl hOξ)
    (fun f hf => subset_span (hJ5 f ((mem_nonUnitSpan hξl hOξ).mp hf).1 ((mem_nonUnitSpan hξl hOξ).mp hf).2))
    (span_le.mpr fun f hf => mem_one_of_mem (hJO hf))
    (fun i => i.elim0)
    (fun m hm => ((mem_interSubmodule hOξ).mp hm).1)
    (pow_mul_le_of_le_span_sup_of_mul_self_le hφO hJφI hI1 (fun m hm => ((mem_interSubmodule hOξ).mp hm).1)
      le_sup_left t1 ht1)
  refine ⟨max (max eL t2) 1, fun e he g hg0 R' hgJ hR' hR'ξ => ?_⟩
  have he1 : 1 ≤ e := le_of_max_le_right he
  have heL : eL ≤ e := le_trans (le_max_left _ _) (le_of_max_le_left he)
  have ht2e : t2 ≤ 2 * e := by
    have : t2 ≤ e := le_trans (le_max_right _ _) (le_of_max_le_left he)
    omega
  
  obtain ⟨hR'l, hR'loc⟩ := hB.spec_iff.mp hR'
  have hadjR' : Algebra.adjoin k (↑O ∪ (fun f => f / g) ''
      weightedBlowupIdeal (fun _ => chartPreimageIdeal O ρ φ S s d) (fun _ => Set.range x) (closureIdeal ξ) e (2 * e) O) ≤ R' :=
    (le_normalization _).trans hR'loc.1
  have hOR' : O ≤ R' := fun z hz => hadjR' (Algebra.subset_adjoin (Or.inl hz))
  have hJsg : ∀ h ∈ weightedBlowupIdeal (fun _ => chartPreimageIdeal O ρ φ S s d) (fun _ => Set.range x) (closureIdeal ξ) e (2 * e) O,
      h / g ∈ R' := fun h hh => hadjR' (Algebra.subset_adjoin (Or.inr ⟨h, hh, rfl⟩))
  obtain ⟨j, hjJ, hju, hjdiv, hxdiv, hcldiv, hgunit⟩ :=
    exists_generator_of_weightedBlowupIdeal_div_mem hB hOR' hR'ξ hR'l hξl hJO ⟨_, hn0, isUnitIn_pow hφ n0⟩ x
      (fun i => i.elim0) (fun i => i.elim0) e hg0 hgJ hJsg
  have hWR' := weightedBlowupChart_le hξl hOR' hR'ξ hjdiv hxdiv hcldiv
  obtain ⟨B, ⟨hBW, hdom⟩, -⟩ := hB.centre hR'l hWR'
  obtain ⟨hBl, hBloc⟩ := hB.spec_iff.mp hBW
  have hBR' : B ≤ R' := hdom.1
  have hBξ : B ≤ ξ := hBR'.trans hR'ξ
  have hWB : weightedBlowupChart O ξ (chartPreimageIdeal O ρ φ S s d) x j e ≤ B := hBloc.1
  have hOB : O ≤ B := le_weightedBlowupChart.trans hWB
  have hbcB : blowupChart O (chartPreimageIdeal O ρ φ S s d) j ≤ B := blowupChart_le_weightedBlowupChart.trans hWB
  have hjO : j ∈ O := hJO hjJ
  have hj0 : j ≠ 0 := hju.2.1
  obtain ⟨hL1, hL2, hL3⟩ := hL e heL (2 * e) (by omega) j (subset_span hjJ) hju B hBl hBξ hBloc
  
  have hjξ : j ∈ ξ := hju.1
  have hTl : IsLocalSubalgebra (residueImage ρ B) := isLocalSubalgebra_residueImage hρ hBξ hBl
  have hTloc := isLocalizationOf_residueImage (j := ⟨j, hjξ⟩) (s := s) hρ hOξ hBξ hOB hJO hju hφ
    (ICL := LogRegularModels.integralClosureIdeal (LogRegularModels.normalization (residueImage ρ O))
      ↑(span (↥(LogRegularModels.normalization (residueImage ρ O))) S ^ d))
    hJ0 (fun h hh => (hJc h hh).2) hbcB hL2
  have hd0 : 0 < d := lt_of_lt_of_le Nat.one_pos (le_of_max_le_right hd)
  have hρφ0 : ρ φ ≠ 0 := map_ne_zero_of_isUnitIn hρ hφ
  have hρj0 : ρ ⟨j, hjξ⟩ ≠ 0 := map_ne_zero_of_isUnitIn hρ hju
  obtain ⟨a, haS, ha0, hTa, -⟩ := hBI (residueImage ρ O) (LogRegularModels.normalization (residueImage ρ O)) (residueImage ρ B)
    S (ρ φ ^ s) (ρ ⟨j, hjξ⟩) d (le_normalization _) hSf hSN hd0 (pow_ne_zero _ hρφ0) hρj0
    (hd1 d (le_of_max_le_left hd)) (fun h hh => (hJc h hh).1) (hJ0 j hjJ hjξ) hTl hTloc
  obtain ⟨C', hC'⟩ := hsnc a haS ha0 _ hTa
  obtain ⟨g', hg'0, hg'⟩ := hconf a haS ha0 _ hTa
  have hNT : LogRegularModels.normalization (residueImage ρ O) ≤ residueImage ρ B := by
    have h1 := ((hB.spec_iff.mp hTa).2).1
    refine le_trans ?_ h1
    intro z hz
    exact le_normalization _ (Algebra.subset_adjoin (Or.inl hz))
  obtain ⟨f, hfI, hfα⟩ := hDG ξ ρ c y0 (closureIdeal ξ O) _ _ g' hξl hρ hy0 (fun z hz => hz.2 hOξ) hTl hNT hg'0 hg'
  have hNy := exists_mul_sub_sum_mem_interSubmodule_of_residueImage hρ hξl hOξ hBξ hJO hjJ hju hL2 f hfI hfα x
  have hclB := hL3 f (fun l => (mem_nonUnitSpan hξl hOξ).mpr ⟨(hfI l).1, (hfI l).2 hOξ⟩) hNy
  
  have hnuB : ∀ z ∈ O, z ∈ LogRegularModels.nonUnits ξ → z / j ^ (2 * e) ∈ B := fun z hz hzn =>
    hWB (Algebra.subset_adjoin (Or.inr ⟨z, subset_span ⟨hz, hzn⟩, rfl⟩))
  have hjφ : j / (φ : K) ∈ B :=
    div_mem_of_isUnitIn_of_sub_mul_mem_nonUnits hBl hBξ hOB hφO hφ0 hjO hju he1 (hJ2 j hjJ) hnuB
  have hφj : (φ : K) ^ n0 / j ∈ B :=
    hWB (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨_, subset_span hn0, rfl⟩))))
  have hclmul : ∀ b ∈ B, ∀ z ∈ closureIdeal ξ B, b * z ∈ closureIdeal ξ B := by
    intro b hb z hz
    rw [mem_closureIdeal hBξ] at hz ⊢
    exact ⟨B.mul_mem hb hz.1, mul_mem_nonUnits (hBξ hb) hz.2⟩
  
  have hA'B : localizationAtUnitsOf B (blowupChart O (chartPreimageIdeal O ρ φ S s d) j) ≤ B :=
    localizationAtUnitsOf_le hbcB
  have hφA' : (φ : K) ∈ localizationAtUnitsOf B (blowupChart O (chartPreimageIdeal O ρ φ S s d) j) :=
    le_localizationAtUnitsOf (le_blowupChart hφO)
  have hresA' : residueImage ρ B ≤ residueImage ρ (localizationAtUnitsOf B (blowupChart O (chartPreimageIdeal O ρ φ S s d) j)) := by
    intro z hz
    obtain ⟨w, hwB, rfl⟩ := mem_residueImage.mp hz
    obtain ⟨n, hn, t, ht, htu, hsub⟩ := hL2 w hwB
    have hA : n / t ∈ localizationAtUnitsOf B (blowupChart O (chartPreimageIdeal O ρ φ S s d) j) := ⟨n, hn, t, ht, htu, rfl⟩
    have hξnt : n / t ∈ ξ := hBξ (hA'B hA)
    refine mem_residueImage.mpr ⟨⟨n / t, hξnt⟩, hA, ?_⟩
    exact (map_mk_eq_of_sub_mem_nonUnits hρ w.2 hξnt ((mem_closureIdeal hBξ).mp hsub).2).symm
  have hdivA' : ∀ z ∈ localizationAtUnitsOf B (blowupChart O (chartPreimageIdeal O ρ φ S s d) j),
      z ∈ LogRegularModels.nonUnits ξ → z / (φ : K) ∈ closureIdeal ξ B := by
    rintro z ⟨n, hn, t, ht, htu, rfl⟩ hzn
    have hnξ : n ∈ ξ := hBξ (hbcB hn)
    have hnn : n ∈ LogRegularModels.nonUnits ξ := by
      refine ⟨hnξ, fun hnu => hzn.2 ?_⟩
      have htξ : LogRegularModels.IsUnitIn ξ t := ⟨hBξ htu.1, htu.2.1, hBξ htu.2.2⟩
      refine ⟨by rw [div_eq_mul_inv]; exact ξ.mul_mem hnu.1 htξ.2.2, div_ne_zero hnu.2.1 htξ.2.1, ?_⟩
      rw [inv_div, div_eq_mul_inv]; exact ξ.mul_mem htξ.1 hnu.2.2
    have h1 := hL1 n hn hnn
    have h2e : 2 * e - e = e := by omega
    rw [h2e] at h1
    have hje : j ^ e / (φ : K) ∈ B := by
      have : j ^ e / (φ : K) = j / (φ : K) * j ^ (e - 1) := by
        rw [div_mul_eq_mul_div, ← pow_succ', Nat.sub_add_cancel he1]
      rw [this]; exact B.mul_mem hjφ (B.pow_mem (hOB hjO) _)
    have : n / t / (φ : K) = (t⁻¹ * (j ^ e / (φ : K))) * (n / j ^ e) := by
      field_simp
    rw [this]
    exact hclmul _ (B.mul_mem htu.2.2 hje) _ h1
  
  have hEFT_T : IsEssentiallyFiniteType (residueImage ρ B) := by
    have hfin : ((fun z => z / a) '' S).Finite := hSf.image _
    have hAfg := adjoin_union_fg hNc.1 hfin
    have hAsp : SpansFractionField (Algebra.adjoin k (↑(LogRegularModels.normalization (residueImage ρ O)) ∪ (fun z => z / a) '' S)) := by
      intro z
      obtain ⟨u, hu, v, hv, hv0, rfl⟩ := hNc.2.1 z
      exact ⟨u, Algebra.subset_adjoin (Or.inl hu), v, Algebra.subset_adjoin (Or.inl hv), hv0, rfl⟩
    have hch := (hNF hAfg hAsp).1
    exact ⟨_, hch.1, hch.2.1, hTa⟩
  
  have hrad : LogRegularModels.radical B {p} = LogRegularModels.radical B {(φ : K) * ∏ i, x i} := by
    have h := radical_eq_radical_mul_prod_div_pow (n3 := e + 2 * e) hξl hBl hBξ hOB hOξ hφO hφ0 hju (hOB hjO) hpO hpφ x
      (fun i => i.elim0) (fun i => i.elim0) hjφ hφj ht2e hnuB ht2
    simpa using h
  have hcl' : closureIdeal ξ B = LogRegularModels.spanIn B (Set.range x ∪ Set.range fun l => f l / j ^ (2 * e)) := by
    rw [hclB]
    congr 2
    ext z; simp
  obtain ⟨C, hC, b, hb⟩ := hSL B ξ (localizationAtUnitsOf B (blowupChart O (chartPreimageIdeal O ρ φ S s d) j)) ρ {p} {ρ φ} 0 c x
    (fun l => f l / j ^ (2 * e)) φ hBl hξl hBξ hA'B hρ hEFT_T (fun i => i.elim0) hcl' htr hresA' hφA' hφ hdivA'
    ⟨C', hC'⟩ rfl hrad
  
  have hEFT_B : IsEssentiallyFiniteType B := by
    refine ⟨_, weightedBlowupChart_fg hB hO hJO x j e, ?_, hBW⟩
    intro z
    obtain ⟨u, hu, v, hv, hv0, rfl⟩ := hO.2.1 z
    exact ⟨u, le_weightedBlowupChart hu, v, le_weightedBlowupChart hv, hv0, rfl⟩
  have hBn := hSF.normal C hEFT_B hC
  have hgB : LogRegularModels.IsUnitIn B (g / j ^ (e + 2 * e + 1)) := by
    have hmem : g / j ^ (e + 2 * e + 1) ∈ B := hWB (div_pow_mem_weightedBlowupChart hξl hOξ hjJ hj0 g hgJ)
    by_contra hnu
    exact (hdom.2 ⟨hmem, hnu⟩).2 hgunit
  have hJsB : ∀ h ∈ weightedBlowupIdeal (fun _ => chartPreimageIdeal O ρ φ S s d) (fun _ => Set.range x) (closureIdeal ξ) e (2 * e) O,
      h / g ∈ B := by
    intro h hh
    have hmem : h / j ^ (e + 2 * e + 1) ∈ B := hWB (div_pow_mem_weightedBlowupChart hξl hOξ hjJ hj0 h hh)
    have : h / g = h / j ^ (e + 2 * e + 1) * (g / j ^ (e + 2 * e + 1))⁻¹ := by
      have : j ^ (e + 2 * e + 1) ≠ 0 := pow_ne_zero _ hj0
      field_simp
    rw [this]
    exact B.mul_mem hmem hgB.2.2
  have hR'B : R' = B := eq_of_dominates_of_isNormal hB hBl hdom hR' hBn hOB hJsB
  subst hR'B
  refine ⟨C, b, hC, ?_⟩
  rw [hcl']
  congr 1
  ext z
  simp [hb]

theorem chartTransversalization_of_localFacts {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hNF : Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite k) (hI : Desingularization.SemistableReduction.BirationalAlgebra.IntegralClosureProperties k)
    (hLG : Desingularization.SemistableReduction.SingularLocusIdeals.ChartBlowupGeneratesClosureIdeal k) (hSL : Desingularization.LogResolution.RegularSystemMonomials.LogCoordinatesLiftFromResidue k) (hNP : Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedBlowupChartEqAdjoinPow k) (hBI : Desingularization.SemistableReduction.SingularLocusIdeals.BlowupIdentification k) (hDG : Desingularization.SemistableReduction.SingularLocusIdeals.ConormalGenOfDeltaPrincipal k)
    (hSF : Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties k) (hCB : Desingularization.SemistableReduction.SingularLocusIdeals.ConsequencesOfCut k) : Desingularization.LogResolution.RegularSystemMonomials.ChartTransversalization k := by
  intro K K' _ _ _ _ O ξ ρ r c x φ p S hO hξ hρ hφO hφ hxO hpO hpφ hpx hcut hSf hSN hφS hsnc hdisj
  have hSL' : Desingularization.SemistableReduction.SingularLocusIdeals.ExistsSncLogCoordOfResidue k := by
    intro K K' _ _ _ _ B ξ A' ρ πB π' r c x y φ a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16
    exact (hSL B ξ A' ρ πB π' r c x y φ a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16).imp fun C hC => hC.1
  obtain ⟨s₁, d₁, h₁⟩ := Desingularization.SemistableReduction.SingularLocusIdeals.existsChartBlowupSnc hB hNF hI hLG hSL' hNP hBI hDG hSF hCB
    O ξ ρ r c x φ p S hO hξ hρ hφO hφ hxO hpO hpφ hpx hcut hSf hSN hφS hsnc hdisj
  by_cases hr : r = 0
  swap
  · refine ⟨s₁, d₁, fun s hs d hd => ?_⟩
    obtain ⟨e₁, he₁⟩ := h₁ s hs d hd
    exact ⟨e₁, fun e he g hg R' hgJ hR' hR'ξ => ⟨he₁ e he g hg R' hgJ hR' hR'ξ, fun h => absurd h hr⟩⟩
  subst hr
  rcases hdisj with hc0 | ⟨-, y0, hy0, hconf⟩
  · subst hc0
    
    have hnu : ∀ f ∈ LogRegularModels.nonUnits ξ, f = 0 := by
      obtain ⟨C, b, hrC, -, hcl, -⟩ := hcut ξ hξ le_rfl hφ
      intro f hf
      have hmem : f ∈ closureIdeal ξ ξ := ⟨hf.1, fun _ => hf⟩
      rw [hcl] at hmem
      have hempty : ((Set.range fun i => (C.e i : K)) ∪ Set.range fun l => C.y (b l)) = ∅ := by
        have : IsEmpty (Fin C.r) := by rw [← hrC]; infer_instance
        ext z; simp
      rw [hempty] at hmem
      simpa [LogRegularModels.spanIn] using hmem
    refine ⟨s₁, d₁, fun s hs d hd => ?_⟩
    obtain ⟨e₁, he₁⟩ := h₁ s hs d hd
    refine ⟨e₁, fun e he g hg R' hgJ hR' hR'ξ => ?_⟩
    have hsnc' := he₁ e he g hg R' hgJ hR' hR'ξ
    refine ⟨hsnc', fun _ => ?_⟩
    obtain ⟨C, hC⟩ := hsnc'
    refine ⟨C, Function.Embedding.ofIsEmpty, hC, ?_⟩
    ext f
    simp only [closureIdeal, Set.range_eq_empty, LogRegularModels.spanIn, Submodule.span_empty,
      Submodule.bot_coe, Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, hf⟩; exact hnu f (hf hR'ξ)
    · rintro rfl
      exact ⟨R'.zero_mem, fun _ => ⟨ξ.zero_mem, fun h => h.2.1 rfl⟩⟩
  · obtain ⟨s₂, d₂, h₂⟩ := transverseCut_of_conormalGen hB hNF hI hLG hSL hNP hBI hDG hSF hCB O ξ ρ c x φ p S hO hξ hρ hφO hφ hpO hpφ
      hcut hSf hSN hφS hsnc y0 hy0 hconf
    refine ⟨max s₁ s₂, max d₁ d₂, fun s hs d hd => ?_⟩
    obtain ⟨e₁, he₁⟩ := h₁ s (le_of_max_le_left hs) d (le_of_max_le_left hd)
    obtain ⟨e₂, he₂⟩ := h₂ s (le_of_max_le_right hs) d (le_of_max_le_right hd)
    refine ⟨max e₁ e₂, fun e he g hg R' hgJ hR' hR'ξ => ⟨he₁ e (le_of_max_le_left he) g hg R' hgJ hR' hR'ξ, fun _ => ?_⟩⟩
    exact he₂ e (le_of_max_le_right he) g hg R' hgJ hR' hR'ξ

end Desingularization.LogResolution.RegularSystemMonomials
