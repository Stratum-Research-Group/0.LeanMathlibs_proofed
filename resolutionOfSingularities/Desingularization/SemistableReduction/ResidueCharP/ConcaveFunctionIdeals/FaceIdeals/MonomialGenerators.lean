import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdeals.FiniteComponentsAndDivisibility
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ChartMonomialTerms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TaylorMapDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.PolytopeMonoid
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.MonomialGenerators
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem isUnitIn_prod {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {ι : Type*} (s : Finset ι) (f : ι → K)
    (h : ∀ i ∈ s, IsUnitIn R (f i)) : IsUnitIn R (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isUnitIn_one R
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact isUnitIn_mul (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem isUnitIn_of_isMonomialGenerator {K : Type u} [Field K] [Algebra k K] {π : IdealSheaf vk K} {ξ η : Subalgebra vk.integer K} {g m : K}
    (hg : IsMonomialGenerator π ξ g) (hm : m ∈ monomials π ξ) (hle : ξ ≤ η) (hu : IsUnitIn η g) : IsUnitIn η m := by
  obtain ⟨n, hn⟩ := hg.2.2 m hm
  have h0 := ne_zero_of_isMonomialGenerator hg
  have e : m = m / g ^ n * g ^ n := by field_simp
  rw [e]
  exact isUnitIn_mul (isUnitIn_of_le hle hn) (isUnitIn_pow hu n)

theorem exists_monomial_isUnitIn_div_of_le (hB : SpecLocalizationProperties vk) (hI : IdealSheafProperties vk) (hVr : VarietyProperties vk) (hGC : LogCharts.LogChartNearGoodPoint vk) (hCG : LogCharts.PointsOfLogChartGood vk)
    (hMF : LogCharts.MonomialEqUnitMulTerm vk) (hMQ : LogCharts.TermMemMonomialsAndNonUnitIff vk) {K : Type u} [Field K] [Algebra k K] {X V : ModelSpace vk K} {π₀ : IdealSheaf vk K}
    (h : IsGoodModel X π₀ V) {R R' : Subalgebra vk.integer K} (hR : R ∈ V) (hR' : R' ∈ V) (hle : R ≤ R') {m' : K}
    (hm' : m' ∈ monomials (pullback X π₀) R') : ∃ m ∈ monomials (pullback X π₀) R, IsUnitIn R' (m' / m) := by
  have hV := h.2.2.1
  have hπ := isCoherentIdealSheaf_pullback hI hVr h
  obtain ⟨C⟩ := h.2.2.2.2 R hR
  obtain ⟨A, hA, hRA, hAV⟩ := hVr.pt hV hR
  obtain ⟨S, hSf, hSA, _, hgen⟩ := hπ A hA hAV
  have hAR : A ≤ R := (hB.spec_iff.1 hRA).2.1
  obtain ⟨s, hsA, hsu, a₀, hlog⟩ := hGC K (pullback X π₀) A R hA hRA ⟨S, hSf, hSA, hgen⟩ C
  obtain ⟨hBc, hspec⟩ := hB.away_chart hA hsA hsu.2.1
  have hR'B : R' ∈ spec (away A s) := by
    rw [hspec]
    exact ⟨hVr.chart_mem hV hAV hR' (hAR.trans hle), isUnitIn_of_le hle hsu⟩
  obtain ⟨C', φ, _, _, hQ', _⟩ := hCG K (pullback X π₀) (away A s) C.r C.c C.d C.e C.monoid C.y C.W a₀ hlog R' hR'B
  obtain ⟨q', hq', hq'0, hu'⟩ := hMF K (pullback X π₀) R' ⟨_, hBc, hR'B⟩ C' m' hm'
  obtain ⟨q, hq, f, _, hq0, _, hfu, hu⟩ := hQ' q' hq' hq'0
  have hpt := isPoint_of_mem_of_isSeparatedVariety hVr hV hR
  have hmR := (hMQ K (pullback X π₀) R hpt (hI.at_pt (isOpenSubspace_self hVr hV) hπ hR).1 C q hq hq0).1
  refine ⟨monomialTerm C.e q, hmR, ?_⟩
  have h1 : monomialTerm C.e q ≠ 0 := hmR.2.1
  have h2 : monomialTerm C'.e q' ≠ 0 := (div_ne_zero_iff.1 hu'.2.1).2
  have h3 : monomialTerm C.e f ≠ 0 := hfu.2.1
  have e : m' / monomialTerm C.e q = (m' / monomialTerm C'.e q') * (monomialTerm C'.e q' * monomialTerm C.e f / monomialTerm C.e q) / monomialTerm C.e f := by
    field_simp
  rw [e]
  exact isUnitIn_div (isUnitIn_mul hu' hu) hfu

theorem mul_mem_monomials {K : Type u} [Field K] [Algebra k K] {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} {m m' : K}
    (hm : m ∈ monomials π R) (hm' : m' ∈ monomials π R) : m * m' ∈ monomials π R := by
  refine ⟨mul_mem hm.1 hm'.1, mul_ne_zero hm.2.1 hm'.2.1, fun f hf => ?_⟩
  obtain ⟨hfR, n, hn⟩ := hm.2.2 hf
  obtain ⟨_, n', hn'⟩ := hm'.2.2 hf
  obtain ⟨r, hr, e⟩ := mem_span_singleton.1 hn
  obtain ⟨r', hr', e'⟩ := mem_span_singleton.1 hn'
  refine ⟨hfR, n + n', mem_span_singleton.2 ⟨r * r', mul_mem hr hr', ?_⟩⟩
  rw [pow_add, e, e']
  ring

theorem one_mem_monomials {K : Type u} [Field K] [Algebra k K] {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} (hπ : π R ⊆ R) :
    (1 : K) ∈ monomials π R :=
  ⟨one_mem _, one_ne_zero, fun f hf => ⟨hπ hf, 1, mem_span_singleton.2 ⟨f, hπ hf, by rw [pow_one, mul_one]⟩⟩⟩

theorem prod_mem_monomials {K : Type u} [Field K] [Algebra k K] {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} (hπ : π R ⊆ R)
    {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ monomials π R) : ∏ i ∈ s, f i ∈ monomials π R := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one_mem_monomials hπ
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact mul_mem_monomials (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.MonomialGenerators
