import Desingularization.SemistableReduction.LogChartAlgebra.BoundaryComponentOrders
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartMonomials
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalStructure
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.CommutativeAlgebraAndCones.RationalCones
universe u
variable {k : Type u} [Field k]

theorem laurentMonomial_sum {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) {ι : Type} (s : Finset ι) (f : ι → Fin r → ℤ) :
    LogCharts.laurentMonomial e (∑ i ∈ s, f i) = ∏ i ∈ s, LogCharts.laurentMonomial e (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [LogCharts.EtaleLogCharts.laurentMonomial_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, LogCharts.EtaleLogCharts.laurentMonomial_add, ih]

theorem isUnit_prod {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {ι : Type} (s : Finset ι) (f : ι → K)
    (h : ∀ i ∈ s, Desingularization.LogRegularModels.IsUnitIn R (f i)) : Desingularization.LogRegularModels.IsUnitIn R (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isUnit_one R
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact isUnit_mul (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem isUnit_monomial_of_le_of_isUnit_generator {K : Type u} [Field K] [Algebra k K] {π : Desingularization.LogRegularModels.IdealSheaf k K} {ξ η : Subalgebra k K} {g m : K}
    (hg : IsMonomialGenerator π ξ g) (hm : m ∈ Desingularization.LogRegularModels.monomials π ξ) (hle : ξ ≤ η) (hu : Desingularization.LogRegularModels.IsUnitIn η g) : Desingularization.LogRegularModels.IsUnitIn η m := by
  obtain ⟨n, hn⟩ := hg.2.2 m hm
  have h0 := isMonomialGenerator_ne_zero hg
  have : m = m / g ^ n * g ^ n := by field_simp
  rw [this]; exact isUnit_mul (isUnit_of_le hle hn) (isUnit_pow hu n)

theorem exists_monomial_isUnit_div_of_le (hB : SubalgebraSpectrumProperties k) (hI : CoherentIdealProperties k) (hVr : NormalVarietyProperties k) (hGC : LogCharts.ExistsLogChartNearPoint k) (hCG : LogCharts.LogChartPointHasLogCoord k)
    (hMonomialDivUnitTimesMonomial : LogCharts.MonomialDivisorUnitTimesMonomial k) (hMonoidMonomialsAreMonomial : LogCharts.MonoidMonomialsAreMonomial k) {K : Type u} [Field K] [Algebra k K] {X V : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K}
    (h : IsGoodModelOver X π₀ V) {R R' : Subalgebra k K} (hR : R ∈ V) (hR' : R' ∈ V) (hle : R ≤ R') {m' : K}
    (hm' : m' ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R') : ∃ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R, Desingularization.LogRegularModels.IsUnitIn R' (m' / m) := by
  have hV := h.2.2.1
  have hπ := isIdealSheaf_pullback hI hVr h
  obtain ⟨C⟩ := h.2.2.2.2 R hR
  obtain ⟨A, hA, hRA, hAV⟩ := hVr.pt hV hR
  obtain ⟨S, hSf, hSA, _, hgen⟩ := hπ A hA hAV
  have hAR : A ≤ R := (hB.spec_iff.1 hRA).2.1
  obtain ⟨s, hsA, hsu, a₀, hlog⟩ := hGC K (Desingularization.LogRegularModels.pullback X π₀) A R hA hRA ⟨S, hSf, hSA, hgen⟩ C
  obtain ⟨hBc, hspec⟩ := hB.away_chart hA hsA hsu.2.1
  have hR'B : R' ∈ Desingularization.LogRegularModels.spec (away A s) := by
    rw [hspec]; exact ⟨hVr.chart_mem hV hAV hR' (hAR.trans hle), isUnit_of_le hle hsu⟩
  obtain ⟨C', φ, _, hQ', _, hφu, _⟩ := hCG K (Desingularization.LogRegularModels.pullback X π₀) (away A s) C.r C.c C.d C.e C.Q C.y C.W a₀ hlog R' hR'B
  obtain ⟨a', ha', hu'⟩ := hMonomialDivUnitTimesMonomial K (Desingularization.LogRegularModels.pullback X π₀) R' ⟨_, hBc, hR'B⟩ C' m' hm'
  rw [hQ'] at ha'
  obtain ⟨a, haQ, rfl⟩ := AddSubmonoid.mem_map.1 ha'
  have hpt := isPoint_of_mem_variety hVr hV hR
  have hmR := (hMonoidMonomialsAreMonomial K (Desingularization.LogRegularModels.pullback X π₀) R hpt (hI.at_pt (isOpenIn_self hVr hV) hπ hR).1 C a haQ).1
  refine ⟨LogCharts.laurentMonomial C.e a, hmR, ?_⟩
  have h1 : LogCharts.laurentMonomial C.e a ≠ 0 := Units.ne_zero _
  have h2 : LogCharts.laurentMonomial C'.e (φ a) ≠ 0 := Units.ne_zero _
  have : m' / LogCharts.laurentMonomial C.e a = (m' / LogCharts.laurentMonomial C'.e (φ a)) / (LogCharts.laurentMonomial C.e a / LogCharts.laurentMonomial C'.e (φ a)) := by
    field_simp
  rw [this]; exact isUnit_div hu' (hφu a)

theorem exists_monomialLattice_apply_eq_one (hB : SubalgebraSpectrumProperties k) (hI : CoherentIdealProperties k) (hVr : NormalVarietyProperties k) (hGC : LogCharts.ExistsLogChartNearPoint k) (hCG : LogCharts.LogChartPointHasLogCoord k)
    (hMonomialDivUnitTimesMonomial : LogCharts.MonomialDivisorUnitTimesMonomial k) (hMonoidMonomialsAreMonomial : LogCharts.MonoidMonomialsAreMonomial k) :
    ∀ (K : Type u) [Field K] [Algebra k K] (X : Desingularization.LogRegularModels.Model k K) (π₀ : Desingularization.LogRegularModels.IdealSheaf k K) (V : Desingularization.LogRegularModels.Model k K), IsGoodModelOver X π₀ V →
    ∀ R ∈ V, ∀ ξ : components V (Desingularization.LogRegularModels.pullback X π₀) R, ∃ l ∈ monomialLattice V (Desingularization.LogRegularModels.pullback X π₀) R, l ξ = 1 := by
  intro K _ _ X π₀ V h R hR ξ
  obtain ⟨ξ, hξV, hRξ, hc⟩ := ξ
  obtain ⟨g, hg⟩ := exists_isMonomialGenerator_of_isBoundaryComponent hc
  obtain ⟨m, hm, hu⟩ := exists_monomial_isUnit_div_of_le hB hI hVr hGC hCG hMonomialDivUnitTimesMonomial hMonoidMonomialsAreMonomial h hR hξV hRξ hg.1
  refine ⟨tropicalization V (Desingularization.LogRegularModels.pullback X π₀) R m, AddSubgroup.subset_closure ⟨m, hm, rfl⟩, ?_⟩
  show ord (Desingularization.LogRegularModels.pullback X π₀) ξ m = 1
  refine ord_eq_of_isUnit_div_zpow (n := 1) hg ?_
  have h0 := isMonomialGenerator_ne_zero hg
  have hm0 := ne_zero_of_mem_monomials hm
  have : m / g ^ (1 : ℤ) = (g / m)⁻¹ := by rw [zpow_one, inv_div]
  rw [this]; exact isUnit_inv hu

end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators
