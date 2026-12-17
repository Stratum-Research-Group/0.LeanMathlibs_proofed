import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ToricVerticalPoints.OrdDivisibility
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.LogChartVerticalPoints
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdeals.MonomialGenerators
open scoped BigOperators
namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata.ComponentOrder
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.MonomialGenerators Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem exists_monomial_isUnitIn_div_of_le (hB : SpecLocalizationProperties vk) (hI : IdealSheafProperties vk) (hVr : VarietyProperties vk) (hGC : LogCharts.LogChartNearGoodPoint vk) (hCG : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart.LogChartGoodAtVerticalPoints vk)
    (hMonomialEqUnitMulTerm : LogCharts.MonomialEqUnitMulTerm vk) (hTermMemMonomialsNonUnit : LogCharts.TermMemMonomialsAndNonUnitIff vk) {K : Type u} [Field K] [Algebra k K] {X V : ModelSpace vk K} {π₀ : IdealSheaf vk K}
    (h : IsGoodAtVerticalPoints X π₀ V) {R R' : Subalgebra vk.integer K} (hR : R ∈ V) (hR' : R' ∈ V) (hle : R ≤ R') {m' : K}
    (hm' : m' ∈ monomials (pullback X π₀) R') : ∃ m ∈ monomials (pullback X π₀) R, IsUnitIn R' (m' / m) := by
  have hV := h.2.2.1
  have hπ := isCoherentIdealSheaf_pullback hI hVr h
  by_cases hv' : IsVertical R'
  swap
  · have hπR : pullback X π₀ R ⊆ R := (hI.at_pt (isOpenSubspace_self hVr hV) hπ hR).1
    refine ⟨1, one_mem_monomials hπR, ?_⟩
    rw [div_one]
    exact isUnitIn_of_mem_monomials_of_not_isVertical h hR' hv' hm'
  have hv : IsVertical R := by_contra fun hn => not_isVertical_of_le hle hn hv'
  obtain ⟨C⟩ := h.2.2.2.2.1 R hR hv
  obtain ⟨A, hA, hRA, hAV⟩ := hVr.pt hV hR
  obtain ⟨S, hSf, hSA, _, hgen⟩ := hπ A hA hAV
  have hAR : A ≤ R := (hB.spec_iff.1 hRA).2.1
  obtain ⟨s, hsA, hsu, a₀, hlog⟩ := hGC K (pullback X π₀) A R hA hRA ⟨S, hSf, hSA, hgen⟩ C
  obtain ⟨hBc, hspec⟩ := hB.away_chart hA hsA hsu.2.1
  have hR'B : R' ∈ spec (away A s) := by
    rw [hspec]
    exact ⟨hVr.chart_mem hV hAV hR' (hAR.trans hle), isUnitIn_of_le hle hsu⟩
  obtain ⟨C', φ, _, _, hQ', _⟩ :=
    hCG K (pullback X π₀) (away A s) C.r C.c C.d C.e C.monoid C.y C.W a₀ hlog R' hR'B hv'
  obtain ⟨q', hq', hq'0, hu'⟩ := hMonomialEqUnitMulTerm K (pullback X π₀) R' ⟨_, hBc, hR'B⟩ C' m' hm'
  obtain ⟨q, hq, f, _, hq0, _, hfu, hu⟩ := hQ' q' hq' hq'0
  have hpt := isPoint_of_mem_of_isSeparatedVariety hVr hV hR
  have hmR := (hTermMemMonomialsNonUnit K (pullback X π₀) R hpt (hI.at_pt (isOpenSubspace_self hVr hV) hπ hR).1 C q hq hq0).1
  refine ⟨monomialTerm C.e q, hmR, ?_⟩
  have h1 : monomialTerm C.e q ≠ 0 := hmR.2.1
  have h2 : monomialTerm C'.e q' ≠ 0 := (div_ne_zero_iff.1 hu'.2.1).2
  have h3 : monomialTerm C.e f ≠ 0 := hfu.2.1
  have : m' / monomialTerm C.e q
      = (m' / monomialTerm C'.e q') * (monomialTerm C'.e q' * monomialTerm C.e f / monomialTerm C.e q) / monomialTerm C.e f := by
    field_simp
  rw [this]
  exact isUnitIn_div (isUnitIn_mul hu' hu) hfu

end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata.ComponentOrder
