import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ComponentOrderDivisibility
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogChartLocalization
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogBlowupTaylorProperties
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.BoundaryComponents
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
universe u
variable {k : Type u} [Field k]

theorem laurentMonomial_sum {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) {ι : Type} (s : Finset ι) (f : ι → Fin r → ℤ) :
    LogCharts.laurentMonomial e (∑ i ∈ s, f i) = ∏ i ∈ s, LogCharts.laurentMonomial e (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [LogCharts.GradedCharts.laurentMonomial_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, LogCharts.GradedCharts.laurentMonomial_add, ih]

theorem isUnitIn_prod {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {ι : Type} (s : Finset ι) (f : ι → K)
    (h : ∀ i ∈ s, IsUnitIn R (f i)) : IsUnitIn R (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact isUnitIn_one R
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact isUnitIn_mul (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem isUnitIn_of_le_of_isUnitIn_generator {K : Type u} [Field K] [Algebra k K] {π : IdealSheaf k K} {ξ η : Subalgebra k K} {g m : K}
    (hg : IsMonomialGenerator π ξ g) (hm : m ∈ monomials π ξ) (hle : ξ ≤ η) (hu : IsUnitIn η g) : IsUnitIn η m := by
  obtain ⟨n, hn⟩ := hg.2.2 m hm
  have h0 := ne_zero_of_isMonomialGenerator hg
  have hmeq : m = m / g ^ n * g ^ n := by field_simp
  rw [hmeq]
  exact isUnitIn_mul (isUnitIn_of_le hle hn) (isUnitIn_pow hu n)

theorem exists_monomial_isUnitIn_div_of_le (hB : SubalgebraSpecProperties k) (hI : IdealSheafProperties k) (hVr : VarietyProperties k) (hGC : LogCharts.LogChartOnBasicOpen k) (hCG : LogCharts.LogChartPointHasLogCoord k)
    (hMonomialDivEqUnitMulMonomial : LogCharts.MonomialDivisorEqUnitMulMonomial k) (hMonomialsMemMono : LogCharts.MonomialsMemMono k) {K : Type u} [Field K] [Algebra k K] {X V : BirationalSpace k K} {π₀ : IdealSheaf k K}
    (h : IsGoodOver X π₀ V) {R R' : Subalgebra k K} (hR : R ∈ V) (hR' : R' ∈ V) (hle : R ≤ R') {m' : K}
    (hm' : m' ∈ monomials (pullback X π₀) R') : ∃ m ∈ monomials (pullback X π₀) R, IsUnitIn R' (m' / m) := by
  have hV := h.2.2.1
  have hπ := isCoherentIdeal_pullback hI hVr h
  obtain ⟨C⟩ := h.2.2.2.2 R hR
  obtain ⟨A, hA, hRA, hAV⟩ := hVr.pt hV hR
  obtain ⟨S, hSf, hSA, _, hgen⟩ := hπ A hA hAV
  have hAR : A ≤ R := (hB.spec_iff.1 hRA).2.1
  obtain ⟨s, hsA, hsu, a₀, hlog⟩ := hGC K (pullback X π₀) A R hA hRA ⟨S, hSf, hSA, hgen⟩ C
  obtain ⟨hBc, hspec⟩ := hB.away_chart hA hsA hsu.2.1
  have hR'B : R' ∈ spec (localizationAway A s) := by
    rw [hspec]
    exact ⟨hVr.chart_mem hV hAV hR' (hAR.trans hle), isUnitIn_of_le hle hsu⟩
  obtain ⟨C', φ, _, hQ', _, hφu, _⟩ :=
    hCG K (pullback X π₀) (localizationAway A s) C.r C.c C.d C.e C.Q C.y C.W a₀ hlog R' hR'B
  obtain ⟨a', ha', hu'⟩ := hMonomialDivEqUnitMulMonomial K (pullback X π₀) R' ⟨_, hBc, hR'B⟩ C' m' hm'
  rw [hQ'] at ha'
  obtain ⟨a, haQ, rfl⟩ := AddSubmonoid.mem_map.1 ha'
  have hpt := isPoint_of_mem hVr hV hR
  have hmR := (hMonomialsMemMono K (pullback X π₀) R hpt (hI.at_pt (isOpenIn_self hVr hV) hπ hR).1 C a haQ).1
  refine ⟨LogCharts.laurentMonomial C.e a, hmR, ?_⟩
  have h1 : LogCharts.laurentMonomial C.e a ≠ 0 := Units.ne_zero _
  have h2 : LogCharts.laurentMonomial C'.e (φ a) ≠ 0 := Units.ne_zero _
  have heq : m' / LogCharts.laurentMonomial C.e a =
      (m' / LogCharts.laurentMonomial C'.e (φ a)) / (LogCharts.laurentMonomial C.e a / LogCharts.laurentMonomial C'.e (φ a)) := by
    field_simp
  rw [heq]
  exact isUnitIn_div hu' (hφu a)

theorem exists_monomialLattice_apply_eq_one (hB : SubalgebraSpecProperties k) (hI : IdealSheafProperties k) (hVr : VarietyProperties k) (hGC : LogCharts.LogChartOnBasicOpen k) (hCG : LogCharts.LogChartPointHasLogCoord k)
    (hMonomialDivEqUnitMulMonomial : LogCharts.MonomialDivisorEqUnitMulMonomial k) (hMonomialsMemMono : LogCharts.MonomialsMemMono k) :
    ∀ (K : Type u) [Field K] [Algebra k K] (X : BirationalSpace k K) (π₀ : IdealSheaf k K) (V : BirationalSpace k K), IsGoodOver X π₀ V →
    ∀ R ∈ V, ∀ ξ : components V (pullback X π₀) R, ∃ l ∈ monomialLattice V (pullback X π₀) R, l ξ = 1 := by
  intro K _ _ X π₀ V h R hR ξ
  obtain ⟨ξ, hξV, hRξ, hc⟩ := ξ
  obtain ⟨g, hg⟩ := exists_isMonomialGenerator_of_isBoundaryComponent hc
  obtain ⟨m, hm, hu⟩ := exists_monomial_isUnitIn_div_of_le hB hI hVr hGC hCG hMonomialDivEqUnitMulMonomial hMonomialsMemMono h hR hξV hRξ hg.1
  refine ⟨tropicalization V (pullback X π₀) R m, AddSubgroup.subset_closure ⟨m, hm, rfl⟩, ?_⟩
  show ord (pullback X π₀) ξ m = 1
  refine ord_eq_of_isUnitIn_div_zpow (n := 1) hg ?_
  have h0 := ne_zero_of_isMonomialGenerator hg
  have hm0 := ne_zero_of_mem_monomials hm
  have heq : m / g ^ (1 : ℤ) = (g / m)⁻¹ := by rw [zpow_one, inv_div]
  rw [heq]
  exact isUnitIn_inv hu
