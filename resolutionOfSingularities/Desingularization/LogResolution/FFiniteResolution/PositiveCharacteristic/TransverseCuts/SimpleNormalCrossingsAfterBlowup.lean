import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ChartPreimagePowIdeal
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PDegree
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncOnChartAfterBlowup
universe u

theorem sncOnChartAfterBlowup_of_normalizationFinite {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : SubalgebraSpecProperties k) (hNF : NormalizationFinite k) (hI : IntegralClosureProperties k)
    (hLG : LocalGenerationOnChart k) (hSL : LiftsSncCoordinatesFromClosure k) (hNP : NormalBlowupChartsOfLargePow k) (hBI : UnnormalizedBlowupEqNormalized k) (hDG : ConormalGeneratedOfMinorsPrincipal k)
    (hRegularParameterProperties : RegularParameterProperties k) (hCB : TransverseCutProperties k) : SncOnChartAfterBlowup k := by
  intro K K' _ _ _ _ O ξ ρ r c x φ p S hO hξ hρ hφO hφ hxO hpO hpφ hpx hcut hSf hSN hφS hsnc hcase
  have hOξ := le_of_mem_spec hξ
  have hξl := (hB.spec_iff.1 hξ).1
  have hφ0 : (φ : K) ≠ 0 := hφ.2.1
  have hcd := fun R (hR : R ∈ spec O) (hRξ : R ≤ ξ) (hRφ : IsUnitIn R (φ : K)) =>
    transverseCutWithBoundaryIdeals_properties (ρ := ρ) hB hCB hRegularParameterProperties hO hR hRξ hξ hρ (hcut R hR hRξ hRφ)
  obtain ⟨_, ⟨y0, hcl0, _⟩, _, htr, hx0⟩ := hcd ξ hξ le_rfl hφ
  have hxN : ∀ i, x i ∈ nonUnitsIn ξ := fun i =>
    ((mem_closureIdeal_iff le_rfl).1 (by rw [hcl0]; exact Submodule.subset_span (Or.inl ⟨i, rfl⟩))).2
  obtain ⟨t0, ht0⟩ := exists_pow_mul_mem_residueImage_of_mem_normalization hB hNF hO hξ hρ φ hφO hφ (fun R hR hRξ hRφ => (hcd R hR hRξ hRφ).1)
  have hNc : GlobalPresentations.IsAffineChart (GlobalPresentations.normalization (residueImage ρ O)) := (hNF (residueImage_fg ρ hOξ hO.1) (isFractionSubalgebra_residueImage hB hξ hρ)).1
  obtain ⟨d1, hd1⟩ := hNP (GlobalPresentations.normalization (residueImage ρ O)) S hNc hSf hSN
  refine ⟨t0 + 1, max d1 1, fun s hs d hd => ?_⟩
  obtain ⟨hJO, hJ0, hJc, hJ2, ⟨n0, hn0⟩, hJ5⟩ := chartPreimagePowIdeal_properties hI hρ hOξ hφO hφ hNc.2.2 hSN hφS ht0 hs
  obtain ⟨t1, ht1⟩ := exists_pow_mul_mem_sq_sup_span_range hB hO hξ hφO hφ0 x hxO (fun R hR hRξ hRφ => (hcd R hR hRξ hRφ).2.1)
  obtain ⟨t2, ht2⟩ := exists_pow_mem_spanIn_of_prod_mem_radicalIn hB hO hξ hφO hφ0 (p := p) x hxO (fun R hR hRξ hRφ => (hcd R hR hRξ hRφ).2.2.1)
  have hJφI : Submodule.span O (chartPreimagePowIdeal O ρ φ S s d) ≤ Submodule.span O {(φ : K)} ⊔ spanInterNonunits O ξ := by
    refine Submodule.span_le.2 (fun f hf => ?_)
    obtain ⟨u, huO, hu⟩ := hJ2 f hf
    refine Submodule.mem_sup.2 ⟨φ * u, ?_, f - φ * u, (mem_spanInterNonunits_iff hξl hOξ).2 ⟨O.sub_mem (hJO hf)
      (O.mul_mem hφO huO), hu⟩, by ring⟩
    have := Submodule.smul_mem (Submodule.span O {(φ : K)}) (⟨u, huO⟩ : O) (Submodule.mem_span_singleton_self _)
    rwa [Subalgebra.smul_def, smul_eq_mul, mul_comm] at this
  have hI1 : spanInterNonunits O ξ ≤ 1 := fun f hf => mem_one_of_mem ((mem_spanInterNonunits_iff hξl hOξ).1 hf).1
  obtain ⟨eL, hL⟩ := hLG O ξ (spanInterNonunits O ξ) (Submodule.span O (chartPreimagePowIdeal O ρ φ S s d)) (interSubmodule hOξ (spanInterNonunits O ξ) (maximalSqSupSpanRange ξ x))
    r c t1 x (hB.chart hO).1 hξl hOξ (fun f => mem_spanInterNonunits_iff hξl hOξ)
    (fun f hf => Submodule.subset_span (hJ5 f ((mem_spanInterNonunits_iff hξl hOξ).1 hf).1 ((mem_spanInterNonunits_iff hξl hOξ).1 hf).2))
    (Submodule.span_le.2 fun f hf => mem_one_of_mem (hJO hf))
    (fun i => (mem_spanInterNonunits_iff hξl hOξ).2 ⟨hxO i, hxN i⟩) (fun m hm => ((mem_interSubmodule_iff hOξ (I := spanInterNonunits O ξ) (M := maximalSqSupSpanRange ξ x)).1 hm).1)
    (pow_mul_le_of_le_span_sup hφO hJφI hI1 (fun m hm => ((mem_interSubmodule_iff hOξ (I := spanInterNonunits O ξ) (M := maximalSqSupSpanRange ξ x)).1 hm).1) le_sup_left t1 ht1)
  refine ⟨max (max eL t2) 1, fun e he g hg0 R' => ?_⟩
  intro Js hgJ hR' hR'ξ
  have he1 : 1 ≤ e := le_of_max_le_right he
  have heL : eL ≤ e := le_trans (le_max_left _ _) (le_of_max_le_left he)
  have het2 : t2 ≤ e := le_trans (le_max_right _ _) (le_of_max_le_left he)
  have hR'l := hB.spec_iff.1 hR'
  have hadj : Algebra.adjoin k ((O : Set K) ∪ (fun f => f / g) '' Js) ≤ R' :=
    (le_normalization _).trans (le_of_mem_spec hR')
  have hOR : O ≤ R' := fun z hz => hadj (Algebra.subset_adjoin (Or.inl hz))
  have hR'g : ∀ h ∈ Js, h / g ∈ R' := fun h hh => hadj (Algebra.subset_adjoin (Or.inr ⟨h, hh, rfl⟩))
  obtain ⟨j, hjJ, hjξ, hJR, hxR, hIdealLeRing, hgU⟩ := exists_isUnitIn_div_mem_of_div_mem_mulSumPowIdeal hB hOR hR'ξ hR'l.1 hξl hJO
    ⟨_, hn0, isUnitIn_pow hφ n0⟩ x hxO hxN e hg0 hgJ hR'g
  have hj0 := hjξ.2.1
  have hCR := adjoinWeightedQuotients_le_of_div_mem (x := x) (e := e) hξl hOR hR'ξ hJR hxR hIdealLeRing
  obtain ⟨B, ⟨hBC, hDom⟩, -⟩ := hB.centre hR'l.1 hCR
  have hBl := (hB.spec_iff.1 hBC).1
  have hBloc := (hB.spec_iff.1 hBC).2
  have hBξ : B ≤ ξ := hDom.1.trans hR'ξ
  have hCB' := hBloc.1
  have hOB : O ≤ B := le_adjoinWeightedQuotients.trans hCB'
  have hO1B : adjoinDivSpan O (chartPreimagePowIdeal O ρ φ S s d) j ≤ B := adjoinDivSpan_le_adjoinWeightedQuotients.trans hCB'
  obtain ⟨hcl1, hcl2, hcl3⟩ := hL e heL (2 * e) (by omega) j (Submodule.subset_span hjJ) hjξ B hBl hBξ hBloc
  have hTl := isLocalSubalgebra_residueImage hρ hBξ hBl
  have hTloc := isLocalizationOf_residueImage_adjoin hρ hOξ hBξ hOB hJO (j := ⟨j, hOξ (hJO hjJ)⟩) hjξ (s := s) hφ hJ0
    (fun h hh => (hJc h hh).2) hO1B hcl2
  obtain ⟨a, haS, ha0, hTspec, -⟩ := hBI (residueImage ρ O) (GlobalPresentations.normalization (residueImage ρ O)) (residueImage ρ B) S (ρ φ ^ s)
    (ρ ⟨j, hOξ (hJO hjJ)⟩) d (le_normalization _) hSf hSN (by omega) (pow_ne_zero _ (map_ne_zero_of_isUnitIn hρ hφ))
    (map_ne_zero_of_isUnitIn hρ (b := ⟨j, hOξ (hJO hjJ)⟩) hjξ) (hd1 d (le_of_max_le_left hd)) (fun h hh => (hJc h hh).1)
    (hJ0 j hjJ _) hTl hTloc
  have hNormResidueLe : GlobalPresentations.normalization (residueImage ρ O) ≤ residueImage ρ B := fun z hz =>
    le_of_mem_spec hTspec (le_normalization _ (Algebra.subset_adjoin (Or.inl hz)))
  have hTess : IsEssentiallyFiniteType (residueImage ρ B) := by
    have hfg := fg_adjoin_union hNc.1 (hSf.image (fun f => f / a))
    have hfrac : IsFractionSubalgebra (Algebra.adjoin k ((GlobalPresentations.normalization (residueImage ρ O) : Set K') ∪ (fun f => f / a) '' S)) := by
      intro z
      obtain ⟨u, hu, w, hw, hw0, rfl⟩ := hNc.2.1 z
      exact ⟨u, Algebra.subset_adjoin (Or.inl hu), w, Algebra.subset_adjoin (Or.inl hw), hw0, rfl⟩
    have hch := (hNF hfg hfrac).1
    exact ⟨_, hch.1, hch.2.1, hTspec⟩
  have hTsnc := hsnc a haS ha0 _ hTspec
  have hY : ∃ y : Fin c → K, (∀ l, y l ∈ spanInterNonunits O ξ) ∧ ∀ h ∈ spanInterNonunits O ξ, ∃ (σ : K) (α : Fin c → K) (N : ℕ),
      σ ∈ Submodule.span O (chartPreimagePowIdeal O ρ φ S s d) ^ N ∧ (∀ l, α l ∈ Submodule.span O (chartPreimagePowIdeal O ρ φ S s d) ^ N) ∧
      IsUnitIn B (σ / j ^ N) ∧ σ * h - ∑ l, α l * y l ∈ interSubmodule hOξ (spanInterNonunits O ξ) (maximalSqSupSpanRange ξ x) := by
    rcases hcase with rfl | ⟨rfl, y, hyMG, hΔ⟩
    · refine ⟨Fin.elim0, fun l => l.elim0, exists_mul_mem_interSubmodule_of_no_generators hξl hOξ x ?_ _⟩
      intro h hhO hhN
      have hh : h ∈ closureIdeal ξ ξ := (mem_closureIdeal_iff le_rfl).2 ⟨hOξ hhO, hhN⟩
      rw [hcl0, Set.range_eq_empty y0, Set.union_empty] at hh
      exact hh
    · obtain ⟨g', hg'0, hg'⟩ := hΔ a haS ha0 _ hTspec
      obtain ⟨f, hfI, hfα⟩ := hDG ξ ρ c y (closureIdeal ξ O) (GlobalPresentations.normalization (residueImage ρ O)) (residueImage ρ B) g' hξl hρ hyMG
        (fun f hf => hf.2 hOξ) hTl hNormResidueLe hg'0 hg'
      exact ⟨f, fun l => (mem_spanInterNonunits_iff hξl hOξ).2 ⟨(hfI l).1, (hfI l).2 hOξ⟩,
        exists_mul_sub_sum_mem_interSubmodule hρ hξl hOξ hBξ hJO hjJ hjξ hcl2 f hfI hfα x⟩
  obtain ⟨y, hyI, hyσ⟩ := hY
  have hclB := hcl3 y hyI hyσ
  have hIB : ∀ f ∈ O, f ∈ nonUnitsIn ξ → f / j ^ (2 * e) ∈ B := fun f hfO hfN =>
    hCB' (Algebra.subset_adjoin (Or.inr ⟨f, (mem_spanInterNonunits_iff hξl hOξ).2 ⟨hfO, hfN⟩, rfl⟩))
  have hjB : j ∈ B := hOB (hJO hjJ)
  have hwB : j / φ ∈ B := div_mem_of_sub_mul_mem_nonUnitsIn hBl hBξ hOB hφO hφ0 (hJO hjJ) hjξ he1 (hJ2 j hjJ) hIB
  have hx''B : ∀ i, x i / j ^ (e + 2 * e) ∈ B := fun i =>
    hCB' (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩)))
  have hφjB : (φ : K) ^ n0 / j ∈ B :=
    hO1B (Algebra.subset_adjoin (Or.inr ⟨_, Submodule.subset_span hn0, rfl⟩))
  have hradB := radicalIn_eq_radicalIn_mul_prod_div_pow hξl hBl hBξ hOB hOξ hφO hφ0 hjξ hjB hpO hpφ x hpx hx''B hwB hφjB (e := e)
    (by omega) hIB ht2
  have hA'z : ∀ z ∈ localizationAtUnitsOf B (adjoinDivSpan O (chartPreimagePowIdeal O ρ φ S s d) j), z ∈ nonUnitsIn ξ → z / φ ∈ closureIdeal ξ B := by
    rintro _ ⟨n, hn, s', hs', hsU, rfl⟩ hzN
    have hnN : n ∈ nonUnitsIn ξ := by
      have e1 : n = s' * (n / s') := by field_simp [hsU.2.1]
      rw [e1]; exact mul_mem_nonUnitsIn (hBξ hsU.1) hzN
    have h1 := hcl1 n hn hnN
    rw [show 2 * e - e = e by omega] at h1
    obtain ⟨h1B, h1N⟩ := (mem_closureIdeal_iff hBξ).1 h1
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    have e2 : n / s' / φ = (j / φ * j ^ e' * s'⁻¹) * (n / j ^ (e' + 1)) := by
      field_simp [hsU.2.1]; ring
    rw [e2]
    have hb : j / φ * j ^ e' * s'⁻¹ ∈ B := B.mul_mem (B.mul_mem hwB (B.pow_mem hjB _)) hsU.2.2
    exact (mem_closureIdeal_iff hBξ).2 ⟨B.mul_mem hb h1B, mul_mem_nonUnitsIn (hBξ hb) h1N⟩
  have hTA' : residueImage ρ B ≤ residueImage ρ (localizationAtUnitsOf B (adjoinDivSpan O (chartPreimagePowIdeal O ρ φ S s d) j)) := by
    intro z hz
    obtain ⟨w, hwB', rfl⟩ := mem_residueImage_iff.1 hz
    obtain ⟨n, hn, s', hs', hsU, hcl⟩ := hcl2 w hwB'
    have hns : n / s' ∈ ξ := by
      rw [div_eq_mul_inv]; exact ξ.mul_mem (hBξ (hO1B hn)) (hBξ hsU.2.2)
    refine mem_residueImage_iff.2 ⟨⟨n / s', hns⟩, ⟨n, hn, s', hs', hsU, rfl⟩, ?_⟩
    exact (map_mk_eq_of_sub_mem_nonUnitsIn hρ w.2 hns ((mem_closureIdeal_iff hBξ).1 hcl).2).symm
  obtain ⟨C', hC'⟩ := hTsnc
  obtain ⟨CB, hCBs⟩ := hSL B ξ (localizationAtUnitsOf B (adjoinDivSpan O (chartPreimagePowIdeal O ρ φ S s d) j)) ρ {p} {ρ φ} r c
    (fun i => x i / j ^ (e + 2 * e)) (fun l => y l / j ^ (2 * e)) φ (Desingularization.LogResolution.FFiniteRings.PDegree.essFiniteType_of_fg_of_isFractionSubalgebra hO.1 hO.2.1) hBl hξl hBξ (localizationAtUnitsOf_le hO1B) hρ hTess
    (fun i => div_ne_zero (hx0 i) (pow_ne_zero _ hj0)) hclB htr hTA' (le_localizationAtUnitsOf (le_adjoinDivSpan hφO)) hφ hA'z
    ⟨C', hC'⟩ rfl hradB
  have hBess : IsEssentiallyFiniteType B := by
    refine ⟨_, fg_adjoinWeightedQuotients hB hO hJO x j e, fun z => ?_, hBC⟩
    obtain ⟨u, hu, w, hw, hw0, rfl⟩ := hO.2.1 z
    exact ⟨u, le_adjoinWeightedQuotients hu, w, le_adjoinWeightedQuotients hw, hw0, rfl⟩
  have hBn : IsNormal B := hRegularParameterProperties.normal CB hBess hCBs
  have hu : g / j ^ (e + 2 * e + 1) ∈ B := hCB' (div_pow_mem_adjoinWeightedQuotients hξl hOξ hjJ hj0 g hgJ)
  have huB : IsUnitIn B (g / j ^ (e + 2 * e + 1)) := by
    by_contra hc; exact (hDom.2 ⟨hu, hc⟩).2 hgU
  have hsub : ∀ h ∈ Js, h / g ∈ B := by
    intro h hh
    have e1 : h / g = h / j ^ (e + 2 * e + 1) * (g / j ^ (e + 2 * e + 1))⁻¹ := by
      field_simp
    rw [e1]; exact B.mul_mem (hCB' (div_pow_mem_adjoinWeightedQuotients hξl hOξ hjJ hj0 h hh)) huB.2.2
  rw [eq_of_mem_spec_normalizedBlowupChart hB hBl hDom hR' hBn hOB hsub]
  exact ⟨CB, hCBs⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
